module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Clip
public import Mathlib.Analysis.Convex.Deriv

/-! From a small secant (for a truncation) to successful sampling. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set

variable {X : Type*} {u : X → EReal} {s : Set X} {m : ℝ}

lemma bddBelow_clip (hb : ∀ x, (m : EReal) ≤ u x) (a : ℝ) :
    BddBelow ((clip a ∘ u) '' s) := by
  refine ⟨min a m,?_⟩
  rintro _ ⟨x,-,rfl⟩
  exact (le_clip ((EReal.bot_lt_coe _).trans_le (hb x)).ne').mpr
    ⟨min_le_left ..,(EReal.coe_le_coe_iff.mpr (min_le_right ..)).trans (hb x)⟩

lemma inf_lb (hb : ∀ x, (m : EReal) ≤ u x) :
    (m : EReal) ≤ sInf (u '' s) :=
  le_sInf (by rintro _ ⟨x,-,rfl⟩; exact hb x)


lemma sInf_clip (hb : ∀ x, (m : EReal) ≤ u x) (hs : s.Nonempty) (a : ℝ) :
    sInf ((clip a ∘ u) '' s) = clip a (sInf (u '' s)) := by
  have hn x := ((EReal.bot_lt_coe _).trans_le (hb x)).ne'
  have hi := ((EReal.bot_lt_coe _).trans_le (inf_lb (s := s) hb)).ne'
  apply le_antisymm
  · refine (le_clip hi).mpr ⟨?_,le_sInf ?_⟩
    · obtain ⟨x,hx⟩ := hs
      exact (csInf_le (bddBelow_clip hb a) ⟨x,hx,rfl⟩).trans (clip_le (hn x))
    · rintro _ ⟨x,hx,rfl⟩
      exact (EReal.coe_le_coe_iff.mpr (csInf_le (bddBelow_clip hb a) ⟨x,hx,rfl⟩)).trans
        (clip_le_self (hn x))
  refine le_csInf (hs.image _) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (le_clip (hn x)).mpr ⟨clip_le hi,
    (clip_le_self hi).trans (sInf_le ⟨x,hx,rfl⟩)⟩

/-- Trial success: low value, derivative from the left, and slope control after
the test depth for the infimum function `v`, including finiteness here. -/
def Tested (c d j high : ℝ) (v : ℝ → EReal) : Prop :=
  ∃ h : ℝ → ℝ, (∀ x, c ≤ x → (h x : EReal) = v x) ∧ h d < high ∧
    (∃ p ≤ j, HasDerivWithinAt h p (Iio d) d) ∧
    ∀ x y : ℝ, d ≤ x → x ≤ y → h y - h x ≤ j * (y - x)


variable {c d j high a : ℝ} {v : ℝ → EReal}

private lemma slope_after {f : ℝ → ℝ} (hcd : c < d)
    (hc : ConcaveOn ℝ (Ici c) f) (hj : f d - f c ≤ j * (d-c))
    {x y : ℝ} (hd : d ≤ x) (hxy : x ≤ y) :
    f y - f x ≤ j * (y - x) := by
  have hx := hcd.trans_le hd
  rcases hxy.eq_or_lt with rfl | hy
  · simp
  rw [← div_le_iff₀ (by linarith : 0 < y-x)]
  refine (hc.slope_anti_adjacent self_mem_Ici (hx.trans hy).le hx hy).trans ?_
  refine le_trans ?_ ((div_le_iff₀ (sub_pos.mpr hcd)).mpr hj)
  simp only [← slope_def_field]
  exact hc.slope_anti self_mem_Ici ⟨hcd.le,hcd.ne'⟩ ⟨hx.le,hx.ne'⟩ hd

lemma Tested.of_concave {h : ℝ → ℝ} (he : ∀ x, c ≤ x → (h x : EReal) = v x)
    (hcd : c < d) (hc : ConcaveOn ℝ (Ici c) h)
    (hl : h d < high) (hj : h d - h c ≤ j * (d-c)) : Tested c d j high v := by
  have hd : DifferentiableWithinAt ℝ h (Iio d) d := by
    simpa using (hc.neg.differentiableWithinAt_Iio_of_mem_interior (x := d)
      (by simpa using hcd)).neg
  refine ⟨h,he,hl,⟨_,?_,hd.hasDerivWithinAt⟩,fun _ _ => slope_after hcd hc hj⟩
  refine (hc.leftDeriv_le_slope self_mem_Ici hcd.le hcd hd).trans ?_
  rwa [slope_def_field,div_le_iff₀ (by linarith)]


lemma Tested.of_secant
    (hv : ∀ x, v x ≠ ⊥)
    (hm : MonotoneOn v (Ici c))
    (hc : ∀ b, ConcaveOn ℝ (Ici c) (clip b ∘ v))
    (hcd : c < d) (ha : high ≤ a)
    (hl : clip a (v d) < high)
    (hj : clip a (v d) - clip a (v c) ≤ j * (d-c)) :
    Tested c d j high v := by
  have hd := clip_eq_of_lt (hv _) (hl.trans_le ha)
  have hd' : v d < (a:EReal) := by
    simpa [hd] using EReal.coe_lt_coe_iff.mpr (hl.trans_le ha)
  have hsmall x (hcx : c ≤ x) (hxd : x ≤ d) : v x < (a:EReal) :=
    (hm hcx hcd.le hxd).trans_lt hd'
  let h x := (v x).toReal
  have clip' x (b : ℝ) (hlt : v x < (b:EReal)) : clip b (v x) = h x := by
    rw [show h x = (v x).toReal from rfl, ← EReal.coe_eq_coe_iff,
      coe_clip (hv x), min_eq_right hlt.le]
    exact (EReal.coe_toReal (hlt.trans (EReal.coe_lt_top _)).ne (hv x)).symm
  have hc' := hsmall c le_rfl hcd.le
  rw [clip' _ _ hd'] at hl hj
  rw [clip' _ _ hc'] at hj
  have he x (hx : c ≤ x) : (h x : EReal) = v x := by
    apply EReal.coe_toReal _ (hv _)
    rcases le_total x d with hxd|hdx
    · exact ((hsmall _ hx hxd).trans (EReal.coe_lt_top _)).ne

    intro hh
    obtain ⟨b,hb⟩ := exists_gt (max a (j*(x-d)+h d))
    obtain ⟨hb,hb'⟩ := max_lt_iff.mp hb
    have hdb := clip' _ _ (hd'.trans (EReal.coe_lt_coe_iff.mpr hb))
    have hjb : clip b (v d) - clip b (v c) ≤ j * (d-c) := by
      rwa [hdb,clip' _ _ (hc'.trans (EReal.coe_lt_coe_iff.mpr hb))]
    have hi := slope_after hcd (hc b) hjb le_rfl hdx
    simp only [Function.comp_apply,hdb,hh,clip_top] at hi
    exact hb'.not_ge (sub_le_iff_le_add.mp hi)
  refine Tested.of_concave he hcd ⟨convex_Ici _,?_⟩ hl hj
  intro x hx y hy p q hp hq hpq
  obtain ⟨b,hb⟩ := exists_gt (max (h x) (h y))
  refine le_trans ?_ (EReal.coe_le_coe_iff.mp ((clip_le_self (m := b) (hv _)).trans_eq
    (he _ (convex_Ici c hx hy hp hq hpq)).symm))
  rw [← clip' x b (by rw [← he _ hx,EReal.coe_lt_coe_iff]; exact (max_lt_iff.mp hb).1),
    ← clip' y b (by rw [← he _ hy,EReal.coe_lt_coe_iff]; exact (max_lt_iff.mp hb).2)]
  exact (hc b).2 hx hy hp hq hpq


lemma Tested.of_inf_secant {B : ℝ → Set X}
    (hb : ∀ x, (m : EReal) ≤ u x)
    (hm : AntitoneOn B (Ici c)) (hne : ∀ t, (B t).Nonempty)
    (hc : ∀ b, ConcaveOn ℝ (Ici c) (fun t => sInf ((clip b ∘ u) '' B t)))
    (hcd : c < d) (ha : high ≤ a)
    (hh : let h t := sInf ((clip a ∘ u) '' B t)
          h d < high ∧ h d - h c < j * (d-c)) :
    Tested c d j high (fun t => sInf (u '' B t)) := by
  simp_rw [fun t => sInf_clip hb (hne t)] at hh hc
  exact Tested.of_secant (fun _ => ((EReal.bot_lt_coe _).trans_le (inf_lb hb)).ne')
    (fun _ hx _ hy h => sInf_le_sInf (image_mono (hm hx hy h))) hc hcd ha hh.1 hh.2.le

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
