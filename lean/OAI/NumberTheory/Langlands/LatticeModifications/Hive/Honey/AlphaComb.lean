module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.MatrixLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cast

/-!
# A rational matrix acting diagonally on all parts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix Period FieldSetup Rep
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

def comb (z : Fˣ) : GL S.Main ℚ :=
  blocksL (fun _ => blocksL (fun _ => Units.map (coeffQ F).toMonoidHom z))

lemma comb_apply (z : Fˣ) (i j) :
    comb S z i j = if i.1 = j.1 ∧ i.2.1 = j.2.1 then
      coeffQ F z i.2.2 j.2.2 else 0 := by
  rw [comb, blocksL_apply, blocksL_apply, ← ite_and]
  rfl

lemma comb_add (y z : Fˣ) (h : y.val + z.val = 1) :
    (comb S y).val + (comb S z).val = 1 := by
  ext ⟨a, i, k⟩ ⟨b, j, l⟩
  simp only [Matrix.add_apply, comb_apply, Matrix.one_apply, Prod.mk.injEq, ← and_assoc]
  rw [ite_and (a = b ∧ i = j)]
  split
  · rw [← Matrix.add_apply, ← map_add, h, map_one, Matrix.one_apply]
  · exact add_zero _

def shadow (R : Type) [CommRing R] [Algebra ℚ R] (z : Fˣ) : GL S.Main R :=
  mg (algebraMap ℚ R) (comb S z)

lemma map_shadow {R T : Type} [CommRing R] [Algebra ℚ R] [CommRing T] [Algebra ℚ T]
    (f : R →+* T) (z : Fˣ) :
    mg f (shadow S R z) = shadow S T z := by
  have : f.comp (algebraMap ℚ R) = algebraMap ℚ T := Subsingleton.elim _ _
  ext
  exact DFunLike.congr_fun this _

lemma shadow_smul (R : Type) [CommRing R] [Algebra ℚ R]
    (y z : Fˣ) (t : ℚ) (h : z.val = t • y.val) :
    (shadow S R z).val = algebraMap ℚ R t • (shadow S R y).val := by
  ext i j
  simp only [shadow, GeneralLinearGroup.map_apply, Matrix.smul_apply, smul_eq_mul, ← map_mul,
    comb_apply]
  split <;> simp [h, smul_eq_mul]

lemma comb_whole (z : Fˣ)
    (h : ∀ v : AbovePrime F p, ‖algebraMap F v.val.Comp z‖ ≤ 1) :
    Whole (castQ ℚ_[p.val] (comb S z)) := by
  intro i j
  rw [castQ, GeneralLinearGroup.map_apply, comb_apply]
  split
  · rw [← coeff_algebraMap F (padicPlaceFamily F p)]
    exact (coeffP_norm_le ..).mpr h _ _
  · simp

def beam (z : Fˣ) (i : S.Main) : S.Eˣ :=
  Units.map (S.idxEmb i.2.2).toMonoidHom z

lemma shadow_beam (z : Fˣ) :
    S.B * shadow S S.E z = gdiag (beam S z) * S.B := by
  ext ⟨a, i, k⟩ ⟨b, j, l⟩
  rw [gdiag_mul, Units.val_mul, mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, B_apply, ite_and, ite_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_ite_eq_of_mem Finset.univ _ _ (Finset.mem_univ _),
    Finset.sum_ite_eq_of_mem Finset.univ _ _ (Finset.mem_univ _)]
  simp only [shadow, GeneralLinearGroup.map_apply, comb_apply, ← ite_and]
  split
  · simp only [coeffQ, Algebra.leftMulMatrix_eq_repr_mul]
    let x := z.val * basis F l
    have h := congrArg (S.idxEmb k) ((basis F).sum_repr x)
    simp only [map_sum, x, map_mul, AlgHom.commutes, Algebra.smul_def] at h
    rw [show (beam S z _).val = S.idxEmb k z from rfl, ← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · simp

lemma shadow_beam_map {R : Type} [CommRing R] [Algebra ℚ R] (f : S.E →+* R)
    (z : Fˣ) :
    mg f S.B * shadow S R z =
      gdiag (fun i => Units.map f (beam S z i)) * mg f S.B := by
  simpa only [map_mul, map_shadow, map_gdiag] using congrArg (mg f) (shadow_beam S z)

private lemma comb_split_comm {R : Type} [CommRing R] [Algebra ℚ R]
    (f : S.E →+* R) (z : Fˣ) (r : S.Rows R × S.Rows R) :
    Commute (shadow S R z) ((mg f S.B)⁻¹ * S.splitW r * mg f S.B) := by
  have h : Commute (gdiag (fun i => Units.map f (beam S z i))) (S.splitW r) := by
    unfold Commute SemiconjBy
    ext i j
    rw [gdiag_mul, mul_gdiag, splitW_apply]
    split
    · rename_i e
      rw [beam, beam, e.2, mul_comm]
    · rw [mul_zero, zero_mul]
  have hh := (eq_inv_mul_iff_mul_eq).mpr (shadow_beam_map S f z)
  rw [hh]
  simpa [Commute, SemiconjBy, mul_assoc] using
    h.map (MulAut.conj ((mg f S.B)⁻¹))

lemma comb_W_comm (z : Fˣ) (h) :
    Commute (shadow S (Adele ℚ) z) (S.W h) := by
  unfold Commute SemiconjBy
  let : Algebra ℚ (Adele S.E) := ((algebraMap S.E _).comp (algebraMap ℚ S.E)).toAlgebra
  apply glMap_injective _ (Adele.map_injective (algebraMap ℚ S.E))
  rw [map_mul, map_mul, S.isW_solved h, map_shadow]
  exact comb_split_comm S _ z _

lemma comb_Wp_comm (z : Fˣ) (h) :
    Commute (castQ _ (comb S z)) (S.Wp p h) := by
  have H := (comb_W_comm S z h).map (mg (Adele.padic p.val))
  rwa [map_shadow] at H

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
