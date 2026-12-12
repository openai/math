module

public import OAI.NumberTheory.Transcendence.Lefschetz.HB
public import OAI.NumberTheory.Transcendence.Lefschetz.HS
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct

/-! # Finiteness of Betti cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open AlgebraicGeometry

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ)

variable (i : ℤ) (R A : Type) [CommRing R] [CommRing A] [Algebra R A]

/-- Scalar extension on Betti cohomology. -/
abbrev castB : X.HB s R i →ₗ[R] X.HB s A i :=
  X.postSLinear (SFT.anFunctor s) i (Algebra.linearMap R A)

lemma castB_apply (x) :
    X.castB s i R A x =
      X.postS (SFT.anFunctor s) i (algebraMap R A).toAddMonoidHom x := rfl

lemma castB_castB (B : Type) [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (x) :
    X.castB s i A B (X.castB s i R A x) = X.castB s i R B x := by
  rw [castB_apply, castB_apply, ← postS_comp_apply, castB_apply,
    IsScalarTower.algebraMap_eq R A B]
  rfl

lemma castB_injective (K B : Type) [Field K] [CommRing B] [Nontrivial B] [Algebra K B] :
    Function.Injective (X.castB s i K B) := by
  obtain ⟨g, hg⟩ := (Algebra.linearMap K B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K B).injective)
  have he : g.toAddMonoidHom.comp (algebraMap K B).toAddMonoidHom = AddMonoidHom.id _ :=
    congrArg LinearMap.toAddMonoidHom hg
  exact Function.LeftInverse.injective (g := X.postS _ _ g.toAddMonoidHom)
    (fun x => by rw [castB_apply, ← postS_comp_apply, he, postS_id]; rfl)

class HBFinite : Prop where
  finite {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ) (R : Type)
    [CommRing R] [IsNoetherianRing R] : Module.Finite R (X.HB s R i)
  bc {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ) (R A : Type)
    [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing R] [Module.Flat R A] :
    IsBaseChange A (X.castB s i R A)

variable [HBFinite] [IsNoetherianRing R]

instance : Module.Finite R (X.HB s R i) := HBFinite.finite ..

lemma isBaseChange_castB [Module.Flat R A] : IsBaseChange A (X.castB s i R A) :=
  HBFinite.bc ..

lemma span_castB [Module.Flat R A] :
    Submodule.span A (Set.range (X.castB s i R A)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using (X.isBaseChange_castB s i R A).inductionOn with
  | tmul y => exact Submodule.subset_span (Set.mem_range_self y)
  | smul _ _ hx => exact Submodule.smul_mem _ _ hx
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

open Module

variable [Module.Flat R A] {n : Type*} (b : Basis n R (X.HB s R i))

/-- Scalar extension of a basis. -/
def castBasis : Basis n A (X.HB s A i) :=
  (b.baseChange A).map (X.isBaseChange_castB s i R A).equiv

lemma castBasis_apply (j) :
    X.castBasis s i R A b j = X.castB s i R A (b j) := by
  rw [castBasis, Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]

lemma castBasis_repr (x) (j) :
    (X.castBasis s i R A b).repr (X.castB s i R A x) j = algebraMap R A (b.repr x j) := by
  rw [castBasis, Basis.map_repr, LinearEquiv.trans_apply,
    IsBaseChange.equiv_symm_apply, Basis.baseChange_repr_tmul]
  simp [Algebra.smul_def]

end OAI.NumberTheory.Transcendence.Cell
