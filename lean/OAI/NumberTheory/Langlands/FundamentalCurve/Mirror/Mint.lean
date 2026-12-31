module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Linear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Minting scalars

Given height scalar data there are compatible SpaceTensor structures
on neutrals and generics; `mint`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Space ArithmeticIntersections
open scoped Ac

variable {R : Arith}

/-- Scalar compatibility on generics. -/
def Mint (s : Scalar R) [Space R.G] : Prop :=
  ∀ (A : R.Bundle) (a : K0),
    A.map A (tScalar (s a) A.obj) = scalar A.gen a

private def coeff {s : Scalar R} (h : s.Valid) : Coeff R.C where
  toFun := s
  map_add' := h.add
  map_mul' := by intro a b; rw [mul_comm, h.mul, Mor.mul_def]
  map_zero' := by simpa using h.add 0 0
  map_one' := h.one

private theorem exists_space_c {s : Scalar R} (h : s.Valid) :
    ∃ _ : Space R.C, SpaceTensor R.C ∧ ∀ X a, scalar X a = tScalar (s a) X :=
  ⟨.ofTensor (coeff h), .ofTensor _, fun _ _ => rfl⟩

private theorem auxiliary {s : Scalar R} (h : s.Valid) :
    ∃ (_ : Space R.C) (_ : Space R.G),
      SpaceTensor R.C ∧ SpaceTensor R.G ∧ Mint s ∧ Linear R.η := by
  obtain ⟨_, _, hs⟩ := exists_space_c h
  let := Space.along R.ηT
  have h' : Linear R.η := linear_along _
  refine ⟨inferInstance, inferInstance, inferInstance, .along _, ?_, h'⟩
  intro A a
  rw [← hs, Arith.Bundle.map, h', nat, IsoA.inv_hom_seq]

theorem mint_generic {s : Scalar R} (h : s.Valid) :
    ∃ _ : Space R.G, SpaceTensor R.G ∧ Mint s := by
  obtain ⟨_, _, _, _, hs, _⟩ := auxiliary h
  exact ⟨inferInstance, inferInstance, hs⟩

/-- Mint compatible scalar actions on neutrals and generics. -/
theorem mint [R.NeutralTensor] {s : Scalar R} (h : s.Valid) :
    ∃ (_ : Space R.G) (_ : Space R.N),
      SpaceTensor R.G ∧ SpaceTensor R.N ∧ Mint s ∧ Linear R.nGen := by
  obtain ⟨_, _, _, _, hs, hη⟩ := auxiliary h
  let : Space R.N := {
    scalar X := scalar (R.nObj X)
    nat a _ _ f := nat a (R.nObj.map f)
  }
  have hn : Linear R.nObj := fun _ _ => rfl
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, hs, (hn.seq hη).congr R.nGenericIso⟩
  exact ⟨fun X a => SpaceTensor.scalar_eq_t (R.nObj X) a⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
