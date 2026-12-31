module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.PPTerm.CostTopology
import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! Stability of trial values at changing scales. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}
    {V : C → Type} {I : Type}

structure Smooth (r : ℝ → WinRead S) : Prop where
  good (d) : (r d).Good d
  slip (d d' : ℝ) {V : C → Type} {I : Type} {X} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    |(r d).val t x a - (r d').val t x a| ≤ |d-d'| * S.mass X

def spin (r : ℝ → WinRead S) (m d : ℝ) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :=
  (r (m*d)).val t x (fun i => m*a i) / m

variable {r : ℝ → WinRead S}

theorem Smooth.spin_bound (h : Smooth r) {m} (hm : 0 < m)
    (d : ℝ) (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    spin r m d t x a ∈ Set.Icc 0 (max d 0 * S.mass X) := by
  refine ⟨div_nonneg (val_nonneg ..) hm.le, (div_le_iff₀ hm).mpr ((h.good _).val_le .. |>.trans ?_)⟩
  rw [mul_comm _ m, ← mul_assoc, mul_max_of_nonneg _ _ hm.le, mul_zero]

theorem Smooth.spin_dist (h : Smooth r) {m} (hm : 0 < m)
    (d d' : ℝ) (t : PPTrial V I X)
    (x y : ∀ {Y}, V Y → S.pred Y) (a b : I → ℝ) :
    |spin r m d t x a - spin r m d' t y b| ≤
      |d-d'| * S.mass X +
      t.cost (fun {Y} => Sum.elim (fun i => max d' 0 * dist (x i) (y i))
        (fun i => |a i-b i| * S.mass Y)) := by
  rw [spin, spin, ← sub_div, abs_div, abs_of_pos hm, div_le_iff₀ hm,
    mul_comm _ m, mul_add]
  apply (abs_sub_le _ ((r (m*d')).val t x (fun i => m*a i)) _).trans
  apply add_le_add
  · refine (h.slip ..).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos hm, mul_assoc]
  · refine ((h.good _).abs_val ..).trans ?_
    rw [← PPTerm.cost_post (m * ·) (mul_zero _) (mul_add _)]
    refine (t.cost_congr ?_).le
    intro Y i
    cases i with
    | inl i =>
      simp only [Sum.elim_inl, ← mul_assoc, mul_max_of_nonneg _ _ hm.le, mul_zero]
    | inr i =>
      simp only [Sum.elim_inr, ← mul_sub, abs_mul, abs_of_pos hm, mul_assoc]

theorem spin_limit_continuous {J Z : Type} [TopologicalSpace Z] {l : Filter J} [l.NeBot]
    {r : J → ℝ → WinRead S} {m : J → ℝ}
    (h : ∀ j, Smooth (r j)) (hm : ∀ j, 0 < m j)
    {d : Z → ℝ} (hd : Continuous d) (t : PPTrial V I X)
    (x : Z → J → ∀ {Y}, V Y → S.pred Y)
    (bd : Z → Z → ∀ {Y}, V Y → ℝ)
    {a : Z → I → ℝ} (ha : ∀ i, Continuous (fun z => a z i))
    (hb : ∀ z ⦃Y⦄ (i : V Y), Tendsto (fun w => bd w z i) (𝓝 z) (𝓝 0))
    (hx : ∀ w z j ⦃Y⦄ (i : V Y), dist (x w j i) (x z j i) ≤ bd w z i)
    {f : Z → ℝ}
    (hf : ∀ z, Tendsto (fun j => spin (r j) (m j) (d z) t (x z j) (a z)) l (𝓝 (f z))) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let c (w : Z) := t.cost (fun {Y} => Sum.elim (fun i => max (d z) 0 * bd w z i)
    (fun i => |a w i-a z i| * S.mass Y))
  have hc : Tendsto c (𝓝 z) (𝓝 0) := by
    rw [← t.cost_zero]
    apply t.tendsto_cost
    rintro Y (i|i)
    · simpa only [Sum.elim_inl, mul_zero] using (hb z i).const_mul (max (d z) 0)
    · simpa using (((ha i).tendsto z).sub_const (a z i)).abs.mul_const (S.mass Y)
  have u := ((((hd.tendsto z).sub_const (d z)).abs).mul_const (S.mass X)).add hc
  simp only [sub_self, abs_zero, zero_mul, add_zero] at u
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ u)
  intro w
  rw [Real.dist_eq]
  refine le_of_tendsto' ((hf w).sub (hf z)).abs fun j =>
    ((h j).spin_dist (hm j) ..).trans (add_le_add le_rfl (t.cost_mono ?_))
  rintro Y (i|i)
  · exact mul_le_mul_of_nonneg_left (hx w z j i) (le_max_right ..)
  · exact le_rfl

theorem spin_limit {J : Type} (l : Ultrafilter J)
    {r : J → ℝ → WinRead S} {m : J → ℝ}
    (h : ∀ j, Smooth (r j)) (hm : ∀ j, 0 < m j)
    (d : ℝ) (t : PPTrial V I X)
    (x : J → ∀ {Y}, V Y → S.pred Y) (a : I → ℝ) :
    let f j := spin (r j) (m j) d t (x j) a
    Tendsto f l (𝓝 (limUnder l f)) := by
  intro f
  have hle : (l.map f).toFilter ≤ principal (Set.Icc 0 (max d 0 * S.mass X)) :=
    le_principal_iff.mpr (show ∀ᶠ j in l.toFilter, f j ∈ _ from
      Eventually.of_forall fun j => (h j).spin_bound (hm j) ..)
  obtain ⟨v,_,hv⟩ := isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc _ hle
  change Tendsto f l (𝓝 v) at hv
  rw [hv.limUnder_eq]; exact hv

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
