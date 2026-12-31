module
public import OAI.NumberTheory.Langlands.RepeatGate

/-!
Represent gates on a repeated row as coming from a fixed object via additive functor.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Row
noncomputable section

open scoped Ac

variable {C D : Ac} [Tensor D] [Rows D]
  (A : Row D) (F : AF C D) {W : C} (e : IsoA (F W) A.obj)
  {I J : Type*} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

/-- Realize the row on repetitions of W. -/
def repsVia (I : Type*) [Finite I] [Nonempty I] :
    IsoA (F (bipro (fun _ : I => W))) (A.reps I).obj :=
  (F.biproIso _).trans ((bipro.iso (fun _ => e)).trans (A.repsIso I).symm)

theorem repsVia_gate [QLinear C] [QLinear D] (g : MatIso I J) :
    (A.repsVia F e I).hom ≫ₐ (A.gate g).hom =
      F.map (bipro.scalar W g.mat) ≫ₐ (A.repsVia F e J).hom := by
  change _ ≫ₐ (A.repsIso I).hom ≫ₐ bipro.scalar A.obj g.mat ≫ₐ (A.repsIso J).inv = _
  simp only [repsVia, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc, IsoA.inv_hom_seq]
  simp only [bipro.iso]
  rw [← Mor.seq_assoc (F.map _), F.biproIso_scalar, Mor.seq_assoc,
      ← Mor.seq_assoc (bipro.map _), bipro.scalar_natural, Mor.seq_assoc]

end
end OAI.NumberTheory.Langlands.Row
