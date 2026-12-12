module

public import OAI.NumberTheory.Transcendence.Torsion.QZ
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCoefficient
import OAI.NumberTheory.Transcendence.LocalEstimates.BlockMatrices.Wire

/-!
# Hits for packed systems

*Arithmetic estimates* H/K, both arithmetic markings and Betti markings.

A move (`hit`) is indexed by

* block i
* wire j
* vector/covector v
* reverse? (sign is negated for the reverse)

See ShearCoefficient. We use doubled slots (e.g. real/imaginary).
Here:

* naturality under change of marking (conjugation)
* naturality under compatible coefficient maps
* composition law for column moves
* flattening layout incl. total shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Equiv Matrix

variable {ι : Type} {I : ι → Type} {X Y C : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  {W R : Type} [AddCommGroup W] [CommRing R] [Module R W]

section

variable {J : Type} [Fintype J]
local notation "Tag" => J × Bool → W

/-- Label action (of the off-diagonal block, before subtraction).
See ShearCoefficient: `barb` transposes for vector,
uses the column convention as-is for covector.
Coordinate formula chosen to work over modules too. -/
def tip (hot : Bool) : Matrix J J R →+ (Tag) → Tag where
  toFun M x p := mv (barb hot M) (fun j => x (j,p.2)) p.1
  map_zero' := by funext _ _; cases hot <;> simp
  map_add' _ _ := by
    funext _ _
    rw [barb_add,add_mv]
    rfl

theorem tip_add (hot : Bool) (M : Matrix J J R) (x y : Tag) :
    tip hot M (x+y) = tip hot M x + tip hot M y := by
  funext p
  exact congrFun (mv_add _ _ _) _

end

namespace ArithmeticLayout

abbrev Blocks (I : ι → Type) (R : Type) :=
  ∀ i : ι, Matrix (I i) (I i) R

local notation "T" => (fun i => I i × Bool → W)
local notation "Mat" => Blocks I R

variable (e : ArithmeticLayout (fun i => I i × Bool → W) X Y C)

def spool : (∀ i, T i) ≃+ (Sigma I × Bool → W) where
  toFun y p := y p.1.1 (p.1.2,p.2)
  invFun y i p := y (⟨i,p.1⟩,p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Flatten externals. -/
def flat : Y ≃+ (Sigma I × Bool → W) :=
  e.unpack.trans spool

/-- Flatten main. -/
def mainFlat : X ≃+ (Sigma I × Bool → W) × C :=
  e.main.trans (e.flat.prodCongr (.refl _))

variable [∀ i, Fintype (I i)]

/-- Shear given a matrix per block. -/
def sweep (hot : Bool) (M : Mat) : Perm (X × Y) :=
  e.shear hot (fun i => tip hot (M i))

@[simp] theorem sweep_zero (hot : Bool) : e.sweep hot (0 : Mat) = 1 := by
  simp only [sweep, Pi.zero_apply, map_zero]
  exact e.shear_zero hot

theorem sweep_add (hot : Bool) (M N : Mat) :
    e.sweep hot (M+N) = e.sweep hot M * e.sweep hot N := by
  simp only [sweep, Pi.add_apply, map_add]
  exact e.shear_add ..

theorem sweep_neg (hot : Bool) (M : Mat) : e.sweep hot (-M) = (e.sweep hot M)⁻¹ := by
  simp only [sweep, Pi.neg_apply, map_neg]
  exact e.shear_neg ..

variable [DecidableEq ι]

/-- One column shear. -/
def hit (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool)
    (j : I i) (v : I i → R) : Perm (X × Y) :=
  e.shearAt hot i (tip hot (pluck rev j v))

theorem hit_eq_sweep (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool)
    (j : I i) (v : I i → R) :
    e.hit hot i rev j v = e.sweep hot (R := R) (Pi.single i (pluck rev j v)) := by
  unfold hit shearAt sweep
  congr 1
  funext k
  by_cases h : k = i
  · subst k
    simp only [Pi.single_eq_same]
  simp only [Pi.single_eq_of_ne h, map_zero]

theorem hit_add (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool)
    (j : I i) (v : I i → R) (x y : X × Y) :
    e.hit hot i rev j v (x+y) = e.hit hot i rev j v x + e.hit hot i rev j v y := by
  rw [hit_eq_sweep]
  exact e.shear_add_label hot _ (fun _ => tip_add _ _) x y

theorem perm_hit (p : Lists T C)
    (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool) (j : I i)
    (v v' : I i → R) (S : GL (I i) R)
    (hp : ∀ x, p.1 i x = tip false (S⁻¹).val x)
    (hv : v' = (if hot then (S⁻¹).valᵀ else S.val) *ᵥ v) :
    let q : Perm (X × Y) := (e.perm p).prodCongr (Equiv.refl Y)
    q * e.hit hot i rev j v = e.hit hot i rev j v' * q := by
  subst v'
  unfold hit
  apply e.perm_shearAt
  · rintro rfl a
    funext ⟨k,b⟩
    let x := fun j => a (j,b)
    rw [hp]
    change mv _ x k = mv (pluck rev j (S.val *ᵥ v))ᵀ (mv (S⁻¹).valᵀ x) k
    rw [← mul_mv, ← mul_pluck, ← transpose_mul, Units.inv_mul_cancel_left]
    rfl
  · rintro rfl a c
    funext ⟨k,b⟩
    let x := fun j => a (j,b)
    let y := fun j => c (j,b)
    rw [hp, hp]
    change mv (S⁻¹).valᵀ (x - mv (pluck rev j v) y) k =
      (mv (S⁻¹).valᵀ x - mv (pluck rev j ((S⁻¹).valᵀ *ᵥ v)) y) k
    rw [mv_sub, ← mul_mv, mul_pluck]

theorem hit_map {S : Type} [CommRing S] [Module S W]
    (f : R →+* S) (hf : ∀ r (x : W), f r • x = r • x)
    (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool) (j : I i) (v : I i → R) :
    e.hit hot i rev j (f ∘ v) = e.hit hot i rev j v := by
  unfold hit
  congr 1
  funext x p
  change mv (barb hot (pluck rev j (f ∘ v))) _ _ = mv (barb hot (pluck rev j v)) _ _
  rw [← map_pluck, ← barb_map, mv_map _ _ hf]

theorem hit_cast (hot : Bool) (i : ι) [DecidableEq (I i)] (rev : Bool) (j : I i) (v : I i → ℤ) :
    e.hit hot i rev j (fun a => (v a : R)) = e.hit hot i rev j v :=
  e.hit_map (Int.castRingHom R) (fun r x => Int.cast_smul_eq_zsmul R r x) hot i rev j v

variable [Fintype ι]

lemma spool_tip (hot : Bool) (M : Mat) (x : ∀ i, T i) :
    spool (fun i => tip hot (M i) (x i)) =
      tip hot (blockDiagonal' M) (spool x) := by
  have h : barb hot (blockDiagonal' M) =
      blockDiagonal' fun i => barb hot (M i) := by
    cases hot
    · exact blockDiagonal'_transpose _
    rfl
  funext p
  change _ = mv (barb hot (blockDiagonal' M)) _ p.1
  rw [h, LocalEstimates.BlockMatrices.mv_blockDiagonal']
  rfl

lemma sweep_false (M : Mat) (x : X) (y : Y) :
    e.sweep false M (x,y) =
      (x, y - e.flat.symm (tip false (blockDiagonal' M) (e.mainFlat x).1)) := by
  rw [sweep, shear_false]
  change _ = (_, y - e.unpack.symm
    (spool.symm (tip false (blockDiagonal' M) (spool (e.full x).1))))
  rw [← spool_tip, AddEquiv.symm_apply_apply]

lemma sweep_true (M : Mat) (x : X) (y : Y) :
    e.sweep true M (x,y) =
      (x - e.mainFlat.symm (tip true (blockDiagonal' M) (e.flat y),0), y) := by
  rw [sweep, shear_true]
  change _ = (x - e.full.symm
    (spool.symm (tip true (blockDiagonal' M) (spool (e.unpack y))), 0), y)
  rw [← spool_tip, AddEquiv.symm_apply_apply]

variable [∀ i, DecidableEq (I i)]

/-- Accounting for one excursion in total-shear coordinates. -/
def share (M : Mat) (rev : Bool) (j : Sigma I) : Mat :=
  Pi.single j.1 (pluck rev j.2 ((M j.1).col j.2))

theorem sum_share (M : Mat) (rev : Bool) :
    ∑ j, share M rev j = if rev then -M else M := by
  funext i
  simp_rw [share, Fintype.sum_sigma, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [Pi.single_eq_same]
    rw [sum_pluck rev (M i)]
    cases rev <;> rfl
  intro k _ h
  simp [Pi.single_eq_of_ne h.symm]

end ArithmeticLayout
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
