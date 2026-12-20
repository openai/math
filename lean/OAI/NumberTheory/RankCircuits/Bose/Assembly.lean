module

public import OAI.NumberTheory.RankCircuits.Bose.Digit
public import OAI.NumberTheory.RankCircuits.Bose.Width

/-! # Doubling theorem and high temperature width -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Jet
open scoped Classical

variable {S K X : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v) (σ : X → S)

private lemma shifted {t : ℝ} (ht : 0 < t) {r : Pair X} {F} (h : Good r F) (c : ℝ) :
    thin P (σ r.site) (fun p : F => σ p.val.site)
      ((r.score-c)/t) (fun p => (p.val.score-c)/t)
      = (thermal P σ t r F : EReal) := by
  rw [coe_thermal _ h _ ht]

  rw [← model_adjust _ _ _ (-(c/t)), Finset.image_image,
    model_index _ _ _ (fun p : F => adjust (-(c/t)) (billPair σ t p)) (by intro; simp)]
  unfold thin Device.bill Device.price
  apply P.sector_equiv (.prodComm ..)
  · exact (fun _ _ _ h => ⟨h.2,h.1⟩)
  · rintro ⟨e,d⟩
    change (∏ i, Polynomial.X ^ d i).coeff e = if ∑ i, d i = e then 1 else 0
    rw [Finset.prod_pow_eq_pow_sum,Polynomial.coeff_X_pow]
    exact if_congr eq_comm rfl rfl
  · rintro ⟨e,d⟩
    change -((r.score-c)/t)*e + ∑ i : F, ((i.val.score-c)/t) * d i =
      ∑ i : F, (i.val.score/t + -(c/t))*d i - (r.score/t + -(c/t))*e
    simp_rw [sub_div,sub_eq_add_neg]
    ring

theorem doubling (S K : Type) [Field K] : Doubling S K := by
  intro X r F h
  obtain ⟨b,hb⟩ := ((insert r F).finite_toSet.image Pair.score).bddBelow
  refine ⟨(max (∑ p : F, (p.val.score - b)) (∑ p : F, -(p.val.score-r.score))) / 2, ?_⟩
  intro W v P σ t ht
  let site := fun p : F => σ p.val.site
  let row := σ r.site
  let d c := (r.score - c) / (2*t)
  let a c (p : F) := (p.val.score - c) / (2*t)
  let fee := W ((sites r F).image σ) * Real.log 2
  let f u := thermal P σ u r F
  have ht' := mul_pos zero_lt_two ht
  have e c : thin P row site (d c) (a c) = (f (2*t) : EReal) :=
    shifted P σ ht' h c
  have e' c : thick P row site (d c) (a c) = (↑(f t + fee) : EReal) := by
    have ht2 x : 2 * (x / (2*t)) = x / t := by ring
    have es : insert row (Finset.univ.image site) = (sites r F).image σ := by
      ext
      simp [sites,row,site]
    rw [thick_eq,es,EReal.coe_add]
    unfold d a
    simp_rw [ht2]
    exact congrArg (· + (fee : EReal)) (shifted P σ ht h c)

  change |f (2*t) - f t - fee| ≤ _
  rw [show ∀ x : ℝ, x/2/t=x/(2*t) from fun _ => by ring,abs_le]
  constructor
  · have hh := thick_le P row site (a r.score) (fun p =>
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((h p.val p.property).elim (·.le) (fun h => le_of_eq (congrArg _ h))))
        ht'.le)
    rw [← show d r.score = 0 by simp [d], e',e, ← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    simp_rw [← neg_div, ← Finset.sum_div] at hh
    exact (neg_le_neg (div_le_div_of_nonneg_right (le_max_right ..) ht'.le)).trans
      (show -((∑ p : F, -(p.val.score-r.score)) / (2*t)) ≤ _ by linarith)
  · have hn (p) (hp : p ∈ insert r F) := div_nonneg (sub_nonneg.mpr (hb ⟨p,hp,rfl⟩)) ht'.le
    have hh := thin_le P row site (d b) (a b) (hn _ (by simp))
      (fun p => hn _ (Finset.mem_insert_of_mem p.property))
    rw [e',e,← EReal.coe_add,EReal.coe_le_coe_iff] at hh
    unfold a at hh
    rw [← Finset.sum_div] at hh
    exact le_trans (by linarith)
      (div_le_div_of_nonneg_right (le_max_left ..) ht'.le)


open MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem Air.width_limit {ι : Type*} (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u (𝓝 (gwidth s)) :=
  A.width_of_doubling (doubling S K) s hs

/-- Width formula on any Euclidean slice of an OAI.NumberTheory.ExtendedRiemannHypothesis wire price. -/
theorem width_formula (σ : E → S) (h : ∀ x y, P.d (σ x) (σ y) = dist x y)
    (s : Finset E) (hs : s.Nonempty) : W (s.image σ) = gwidth s :=
  tendsto_nhds_unique tendsto_const_nhds ((Air.const P σ h).width_limit s hs)

end OAI.NumberTheory.RankCircuits.Bose
