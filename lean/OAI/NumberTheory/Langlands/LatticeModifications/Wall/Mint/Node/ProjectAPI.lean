module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-! # Interpolation for vouchers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG

variable {k : Type} [Field k] {X : Node k}

/-- Every certificate for `x` is also one for `y` (even after arbitrary
pullback; the line expression itself can change, but the differential
operator does not change). -/
def Conveys (j : ℕ) (x y : X.K) : Prop :=
  ∀ ⦃Z : Node k⦄ (u : Z.Map X) {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR Z.gd} {A},
    Z.Match H j (u.kPull x) A → Z.Match H j (u.kPull y) A

variable (k) [ChowBM k] [Biv (Space k)] [ChowCharge k]

class ProjectAPI : Prop where
  liftPart {j : ℕ} {X Y : Node k} {u : Y.Map X} {h : u.Strict}
    (a : EO.Calibrates u.map h) (α : X.E) :
    ∃ y, EO.charge y = EO.part j (u.pull α)
  project {j : ℕ} {X Y Z : Node k} {u : Y.Map X} {v : Z.Map Y}
    {h : u.Strict} {g : v.Strict} (a : EO.Calibrates u.map h) (b : EO.Calibrates v.map g)
    {x : X.K} {y : Y.K} {α : X.E} (e : EO.part j (EO.charge x) = EO.part j α)
    (d : EO.charge y = EO.part j (u.pull α)) :
    Conveys j (v.kPull (u.kPull x)) (v.kPull y)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
