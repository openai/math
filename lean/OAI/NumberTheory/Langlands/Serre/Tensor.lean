module

public import OAI.NumberTheory.Langlands.Serre.Desc
public import OAI.NumberTheory.Langlands.Serre.Data.FractionsTensor
public import OAI.CategoryTheory.Langlands.BiexactTensor

/-!
# Tensor descends to the Serre quotient

When tensoring preserves weak isomorphisms, tensor descends along the localization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

variable {C : Ac} [Abel C]

/-- Tensoring preserves weak isomorphisms. -/
def Monoidal (S : Serre C) [SemTensor C] : Prop :=
  ∀ (X : C) ⦃Y Z⦄ ⦃s : Mor Y Z⦄, S.Weak s → S.Weak (X ◁ₐ s)

namespace Quo

open CategoryTheory.Langlands

variable {S : Serre C} (Q : S.Quo)

section

variable [SemTensor C]

include Q in
theorem monoidal_of_exact [TensorExact C]
    (h : ∀ X Y : C, S.null Y → S.null (X ⊗ₒ Y)) : S.Monoidal := by
  intro X Y Z s w
  rw [← Q.map_isIso_iff]
  exact inverts ((tLeft_exact X).seq Q.exact)
    (fun Y hy => (Q.null_iff_isZero _).mp (h X Y hy)) w

theorem dataMonoidal (h : S.Monoidal) : Q.data.Monoidal S.Weak :=
  fun X _ _ _ w => Q.map_isIso (h X w)

variable (h : S.Monoidal)

@[instance_reducible] def semTensor : SemTensor Q.cat :=
  Q.rightFrac.semTensor (Q.dataMonoidal h)

@[instance_reducible] def stFun :
    letI := Q.semTensor h
    STFun C Q.cat :=
  Q.rightFrac.stFun (Q.dataMonoidal h)

theorem tensor_map {X X' Y Y' : C} (f : Mor X X') (g : Mor Y Y') :
    letI := Q.semTensor h
    Q.F.map f ⊗ₐ Q.F.map g = Q.F.map (f ⊗ₐ g) :=
  Q.rightFrac.tensor_map (Q.dataMonoidal h) f g

def tLeftIso (X : C) :
    letI := Q.semTensor h
    AI ((tLeft X).seq Q.F) (Q.F.seq (tLeft (Q.F X))) :=
  ⟨fun _ => .refl _, fun g => by
    erw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
    exact (Q.tensor_map h (aid X) g).symm⟩

def tRightIso (Y : C) :
    letI := Q.semTensor h
    AI ((tRight Y).seq Q.F) (Q.F.seq (tRight (Q.F Y))) :=
  ⟨fun _ => .refl _, fun f => by
    erw [IsoA.refl_hom, IsoA.refl_hom, Mor.seq_aid, Mor.aid_seq]
    exact (Q.tensor_map h f (aid Y)).symm⟩

theorem tensorExact [TensorExact C] :
    letI := Q.semTensor h
    TensorExact Q.cat :=
  letI := Q.semTensor h
  ⟨fun X => (Q.exact_iff _).mpr
    (((tLeft_exact (Q.repr X)).seq Q.exact).of_iso (Q.tLeftIso h _)),
   fun Y => (Q.exact_iff _).mpr
    (((tRight_exact (Q.repr Y)).seq Q.exact).of_iso (Q.tRightIso h _))⟩

@[instance_reducible] def descST {D : Ac} [SemTensor D]
    (G : STFun C D) (hG : G.toAF.Inverts S.Weak) :
    letI := Q.semTensor h
    STFun Q.cat D :=
  Q.rightFrac.descST (Q.dataMonoidal h) G hG

end

variable [Tensor C] (h : S.Monoidal)

@[instance_reducible] def tensor : Tensor Q.cat :=
  Q.rightFrac.tensor (Q.dataMonoidal h)

@[instance_reducible] def tFun :
    letI := Q.tensor h
    TFun C Q.cat :=
  Q.rightFrac.tFun (Q.dataMonoidal h)

@[instance_reducible] def descT {D : Ac} [Tensor D]
    (G : TFun C D) (hG : G.toAF.Inverts S.Weak) :
    letI := Q.tensor h
    TFun Q.cat D :=
  Q.rightFrac.descT (Q.dataMonoidal h) G hG

end Quo

end OAI.NumberTheory.Langlands.Serre
