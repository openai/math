module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Portal.Frame
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Basic
import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Neutral
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Score limits and degree inequalities
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace BundleFam

variable {A B : BundleFam W} {X U : A.obj.Cuts} {Y T : B.obj.Cuts} {r t : ℝ}

theorem Scores.le (hx : A.Scores s X r) {g : I → ℝ} (hg : s.Reads g t)
    (h : ∀ᶠ i in s.filter, (A i).deg (X i) ≤ ↑(g i)) : r ≤ t := by
  refine hx.2.le' hg ?_
  filter_upwards [hx.1,h] with i hi h
  rwa [hi.price, WithBot.coe_le_coe] at h

theorem scores_of_deg {g : I → ℝ} (hg : s.Reads g t)
    (h : ∀ᶠ i in s.filter, (A i).deg (X i) = ↑(g i)) : A.Scores s X t := by
  refine ⟨?_, hg.congr' (h.mono fun i hi => ((A i).price_eq hi).symm)⟩
  filter_upwards [h] with i hi
  rw [Bundle.Good, hi]; simp

theorem exists_scores (ha : s.FitsBundle A) {f : I → ℝ} (hf : s.Bound f)
    (h : ∀ᶠ i in s.filter, ↑(f i) ≤ (A i).deg (X i)) :
    ∃ t, A.Scores s X t := by
  obtain ⟨g,hg,hu⟩ := ha.upper
  have hx : ∀ᶠ i in s.filter, (A i).Good (X i) :=
    h.mono fun i hi => ((WithBot.bot_lt_coe _).trans_le hi).ne'
  refine ⟨_, hx, (hf.between' hg ?_ ?_).reads⟩
  · filter_upwards [hx,h] with i hi h
    rwa [hi.price, WithBot.coe_le_coe] at h
  · filter_upwards [hx,hu] with i hi hu
    specialize hu (X i)
    rwa [hi.price, WithBot.coe_le_coe] at hu

private theorem sub_le {x y : ℝ} {z : WithBot ℝ} (h : ↑x ≤ z + ↑y) :
    ↑(x - y) ≤ z := by
  rw [sub_eq_add_neg, WithBot.coe_add]
  refine (add_le_add_left h _).trans ?_
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

theorem exists_scores₂ (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    {f : I → ℝ} (hf : s.Bound f)
    (h : ∀ᶠ i in s.filter, ↑(f i) ≤ (A i).deg (X i) + (B i).deg (Y i)) :
    (∃ u, A.Scores s X u) ∧ (∃ v, B.Scores s Y v) := by
  obtain ⟨g,hg,hu⟩ := ha.upper
  obtain ⟨k,hk,hv⟩ := hb.upper
  constructor
  · apply exists_scores ha (hf.sub hk)
    filter_upwards [h,hv] with i hi hv
    exact sub_le (hi.trans (add_le_add_right (hv _) _))
  · apply exists_scores hb (hf.sub hg)
    filter_upwards [h,hu] with i hi hu
    rw [add_comm] at hi
    exact sub_le (hi.trans (add_le_add_right (hu _) _))

/-- Transfer any two-cut inequality. -/
theorem Scores.two (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    (hx : A.Scores s X r) (hy : B.Scores s Y t)
    {a b : ℝ} {f g : I → ℝ} (hf : s.Reads f a) (hg : s.Reads g b)
    (h : ∀ᶠ i in s.filter,
      (A i).deg (X i) + (B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (U i) + (B i).deg (T i) + ↑(g i)) :
    ∃ u v, A.Scores s U u ∧ B.Scores s T v ∧ r+t+a ≤ u+v+b := by
  have l := (hx.2.add hy.2).add hf
  have e : ∀ᶠ i in s.filter,
      ↑((A i).price (X i) + (B i).price (Y i) + f i - g i) ≤
        (A i).deg (U i) + (B i).deg (T i) := by
    filter_upwards [h,hx.1,hy.1] with i hi hx hy
    rw [hx.price, hy.price, ← WithBot.coe_add, ← WithBot.coe_add] at hi
    exact sub_le hi
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := exists_scores₂ ha hb (l.sub hg).bound e
  refine ⟨u,v,hu,hv,sub_le_iff_le_add.mp ((l.sub hg).le' (hu.2.add hv.2) ?_)⟩
  filter_upwards [e,hu.1,hv.1] with i hi hu hv
  rwa [hu.price,hv.price, ← WithBot.coe_add, WithBot.coe_le_coe] at hi

variable {C : Stage} {P : StagePortal s (fun i => (W i).C) C}
variable {x y : C.Obj}

theorem relax_grade (c : P.Link A.obj x) (d : P.Link B.obj y)
    (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    {da : x.Cut → WithBot ℝ} {db : y.Cut → WithBot ℝ} {i j : ℝ}
    (ra : Relax (A.Cap c) da i) (rb : Relax (B.Cap d) db j)
    (F : A.obj.Arrow B.obj) (F' : x ⟶ₒ y) (e : c.map d F = F')
    {a b : ℝ} (u v)
    (h : ∀ X Y, c.cut X = u → d.cut Y = v →
      ∃ f g, s.Reads f a ∧ s.Reads g b ∧ ∀ᶠ i in s.filter,
      (A i).deg (X i) + (B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (X i ⊓ (F i).comap (Y i)) +
        (B i).deg ((F i).map (X i) ⊔ Y i) + ↑(g i)) :
    da u + db v + ↑a ≤ da (u ⊓ F'.comap v) + db (F'.map u ⊔ v) + ↑b := by
  subst F'
  apply ra.two rb
  rintro r t ⟨X,rfl,hx⟩ ⟨Y,rfl,hy⟩
  obtain ⟨f,g,hf,hg,hfg⟩ := h X Y rfl rfl
  obtain ⟨p,q,hp,hq,e⟩ := hx.two ha hb hy hf hg hfg
  refine ⟨p,q,⟨_,?_,hp⟩,⟨_,?_,hq⟩,e⟩
  · rw [c.cut_inf,c.cut_comap d]
  · rw [d.cut_sup,c.cut_map d]

end BundleFam

variable [∀ i, (W i).Sound]

namespace ScoreScale.FitsBundle

variable {A B : BundleFam W}

theorem prod (ha : s.FitsBundle A) (hb : s.FitsBundle B) :
    s.FitsBundle (A.prod B) where
  vol := (ha.vol.add hb.vol).congr fun i => (Obj.vol_prod _ _).symm
  mass := (ha.mass.add hb.mass).congr fun i => (Bundle.mass_prod _ _).symm
  upper := by
    obtain ⟨f,hf,hu⟩ := ha.upper
    obtain ⟨g,hg,hv⟩ := hb.upper
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [hu,hv] with i hu hv X
    rw [WithBot.coe_add]
    exact (Bundle.deg_le_split _ _ X).trans (add_le_add (hu _) (hv _))

end ScoreScale.FitsBundle

end OAI.NumberTheory.ShaFiniteness
