module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sheaf

/-! Row families of bare windows -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {S : Theme I} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    (x : Years K S) (π : (W.bind Z).Reindex U) (F : Face) (m : S.Records)

abbrev sliceRows (π : (W.bind Z).Reindex U) (i) (j : H i) := π ⟨i,j⟩

abbrev rowYears (i : L) := x.pull (sliceRows π i)

abbrev rowRec (i : L) : (S.pull (sliceRows π i)).Records := fun j => m (sliceRows π i j)

abbrev scenes (i : L) :=
  (x.rowYears π i).scene (Z i) F (rowRec π m i)

abbrev sheaves (n : ℕ) (i : L) : (x.scenes π F m i).seed.Obj → Prop :=
  (x.rowYears π i).sheaf (Z i) F (rowRec π m i) n

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
