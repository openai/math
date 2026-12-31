module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Knit.Air
public import OAI.NumberTheory.Langlands.Sq.SqProdPi

/-! Year stacks of a fixed vertex. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Scope

open PIT

variable [Serre.Available.{0}] {I : Type} {g : Fog I}
variable {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A} (s : Scope μ Ω)

abbrev cloth (g : Fog I) := Knit.outer s.R.U g
abbrev glow (g : Fog I) := (s.cloth g).flat

abbrev stack (X : g.world) : (s.glow g).world :=
  (s.cloth g).air.obj (fun t => bipro fun _ : s.R.M t => X)

variable {X Y : g.world}

abbrev send (f : Mor X Y) : Mor (s.stack X) (s.stack Y) :=
  (s.cloth g).air.map fun _ => bipro.map fun _ => f

abbrev foil (N : ∀ t, s.R.M t → Sb X) : Sb (s.stack X) :=
  (s.cloth g).air.cut fun t => Sb.prodPi (N t)

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
