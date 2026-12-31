module

public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Lease
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-!
# Lease data for a wider seed graph
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory

namespace Bonus.Port

open DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)

section

variable (q : Aglet I → Prop)

/-- Loose seeds retained by a patch criterion. -/
abbrev trimL : Graph :=
  ⟨{i : P.VL // q i.val.ag}, fun i j => P.EdgeL i.val j.val⟩

abbrev trimMapL : Graph.Map (P.trimL q) P.seedL := ⟨Subtype.val, fun e => e⟩

end

/-- Extension of the sibling actions to the wider seed graph together with
the corresponding lease and trimming guarantee. -/
structure Rider (s : ℕ → ℕ) (π : (I → Tokens) → Prop) {m : Seal.Mode}
    {e : P.Extension} (z : P.Sibling m e) where
  seeds : P.seedL.Rep (P.A.sec m).C.Obj
  link : seeds.pre P.inclL ≅ z.seeds
  lease : Lease (studioLL P π) P.F.cone (P.F.light s) m (P.A.sec m) seeds
  trim (q : Aglet I → Prop) : P.H.PatchL q → seeds.Resolves (P.trimMapL q)

end Bonus.Port
end OAI.NumberTheory.Langlands.LatticeModifications
