module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Maxwell
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Real form of a mixing test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Rotor

open scoped Kronecker

section
variable {R : Type} [RCLike R] {κ : Type} [Fintype κ] [DecidableEq κ]
variable (ι : Type) [Fintype ι] [DecidableEq ι]

lemma nz {g : Matrix κ κ R} (h : star g * g = 1) : g.det ≠ 0 :=
  (Matrix.UnitaryGroup.det_isUnit ⟨g, Matrix.mem_unitaryGroup_iff'.mpr h⟩).ne_zero

lemma mix_rotate {g : Matrix κ κ R} (h : star g * g = 1) :
    star (mixMatrix ι g) * mixMatrix ι g = 1 := by
  rw [mixMatrix_eq]
  exact (Matrix.kronecker_mem_unitary (Matrix.mem_unitaryGroup_iff'.mpr h) (one_mem _)).1

lemma mix_det {g : Matrix κ κ R} (h : g.det ≠ 0) :
    (mixMatrix ι g).det ≠ 0 := by
  rw [mixMatrix_eq, Matrix.det_kronecker]
  simp [h]

lemma mix_nz {g : Matrix κ κ R} (h : star g * g = 1) : (mixMatrix ι g).det ≠ 0 :=
  mix_det ι (nz h)

lemma cmix_det {g : Matrix κ κ ℂ} (h : g.det ≠ 0) :
    (complexMix ι g).det ≠ 0 := by
  rw [complexMix, Matrix.det_reindex_self]
  exact realify_det_ne (mix_det ι h)

end

structure Mixer (R : Type) [RCLike R] (ι : Type) where
  mix {κ : Type} : Matrix κ κ R → Matrix (κ × ι) (κ × ι) ℝ
  good {κ : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {g : Matrix κ κ R}
    (h : star g * g = 1) : (mix g).det ≠ 0

def realm (ι : Type) : Mixer ℝ ι where
  mix := mixMatrix ι
  good h := mix_nz ι h

def dream (ι : Type) : Mixer ℂ (ι × Bool) where
  mix := complexMix ι
  good := by
    intro κ _ _ F E g h
    -- Reconcile Fintype and DecidableEq on product.
    classical
    have : Finite ι := Finite.of_injective (fun i => (i,false)) (fun _ _ h => congrArg Prod.fst h)
    let := Fintype.ofFinite ι
    obtain rfl : F = instFintypeProd _ _ := Subsingleton.elim ..
    obtain rfl : E = instDecidableEqProd := Subsingleton.elim ..
    exact cmix_det ι (nz h)

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

def Still {R : Type} [RCLike R] (m : Mixer R ι) (x : StateSpace A t ι) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : Matrix κ κ R), star g * g = 1 →
    (x.power κ).act (m.mix g) = x.power κ

variable [TensorFacts] [ActionFacts]

lemma apply_dream {κ : Type} [Fintype κ] [DecidableEq κ] (x : ComplexState A t ι)
    {g : Matrix κ κ ℂ} (h : g.det ≠ 0) :
    (x.power κ).act ((dream ι).mix g) =
      ((x.cpower κ).label (mixMatrix ι g)).reindex (Equiv.prodAssoc ..) := by
  classical
  let := Fintype.ofFinite ι
  rw [label, ← act_reindex (realify_det_ne (mix_det ι h)), cpower, cpile, reindex_symm']
  rfl

lemma mx (x : ComplexState A t ι) : x.Maxwell ↔ Still (dream ι) x := by
  constructor
  · intro hx κ _ _ g h
    rw [apply_dream x (nz h), hx g h, cpower, cpile, reindex_symm']; rfl
  · intro hx κ _ _ g h
    apply (isometry_reindex (Equiv.prodAssoc ..)).injective
    rw [← apply_dream _ (nz h), hx g h, cpower, cpile, reindex_symm']; rfl

end Rotor

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
