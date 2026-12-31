module

public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
public import OAI.NumberTheory.Langlands.LMS.Height.Rect
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-! # Varying-row limits of stages with relaxed height -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open Filter Topology
universe u v
variable {ι : Type u} {U : Ultrafilter ι}
  {C : ι → Ac.{u}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{u}} [Tensor D] [Rows D] {V : Type v} {n : V → ℝ}

structure Ultra (R : Row.Limit U C D) (S : ∀ i, Stage (C i) n) (T : Stage D n) where
  gen : VLimit R (fun i => (S i).G) T.G
  loc (v) : VLimit R (fun i => (S i).L v) (T.L v)
  solar (v) {a A} {ha : R.Rep a A} {x X} (hx : (gen.row ha).Rep x X) :
    ((loc v).row ha).Rep (fun i => (S i).R v (x i)) (T.R v X)
  d {a A} {ha : R.Rep a A} {x X} (hx : (gen.row ha).Rep x X)
      {d} (hd : Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 d)) :
    d ≤ T.ht.d X
  get_d {a A} (ha : R.Rep a A) (X : T.G A) :
    ∃ x, (gen.row ha).Strong x X ∧
      Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 (T.ht.d X))
  rect : (∀ᶠ i in U, (S i).ht.Rect) → T.ht.Rect

/-- See StageUltraClosure. -/
class HaveUltra : Prop where
  exists_ultra {ι : Type u} (U : Ultrafilter ι) [(UFrame.mk U).CI]
      {C : ι → Ac.{u}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
      {D : Ac.{u}} [Tensor D] [Rows D] {V : Type v} {n : V → ℝ}
      (R : Row.Limit U C D) (S : ∀ i, Stage (C i) n) : ∃ T, Nonempty (Ultra R S T)

end OAI.NumberTheory.Langlands.LMS.Stage
