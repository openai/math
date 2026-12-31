module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsString
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Finite choice of adapted basis
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pick

open Gauge

variable {m : ℕ} {C R S : Type} [CommRing R] [CommRing S]
  (r : Step m C)

local notation "Sq" T:max => Matrix (Fin m) (Fin m) T
local notation "f" => r.factor

def pick (a : Sq R) (σ : Fin m → Fin m) : Sq R :=
  Matrix.of fun i j => (if r.High f j then 1 else a) i (σ j)

lemma map_pick (a : Sq R) (σ) (φ : R →+* S) :
    φ.mapMatrix (pick r a σ) = pick r (φ.mapMatrix a) σ := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pick,Matrix.of_apply]
  split
  · simp [Matrix.one_apply,apply_ite φ]
  · rfl

private lemma pick_exists [IsLocalRing R] (a : Sq R)
    (p q : Gauge m C R) (t : R)
    (h : matrix p f * r.shrink t f = a * matrix q f) :
    ∃ σ, IsUnit (pick r a σ).det := by
  let v (j k) := fun i => (if r.High f j then 1 else a) i k
  let c (j k) := matrix (if r.High f j then p else q) f k j
  have ht : (fun j => ∑ k, c j k • v j k) = (fun j i => matrix p f i j) := by
    ext j i
    simp only [c,v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    by_cases b : r.High f j
    · simp [b,Matrix.one_apply]
    simp_rw [ite_eq_right b,mul_comm _ (a _ _)]
    rw [← Matrix.mul_apply, ← h]
    simp [Step.shrink,b]
  let d : MultilinearMap R (fun _ : Fin m => Fin m → R) R :=
    Matrix.detRowAlternating.toMultilinearMap
  have e : IsUnit (d (fun j => ∑ k, c j k • v j k)) := by
    rw [ht]
    change IsUnit (matrix p f).transpose.det
    rw [Matrix.det_transpose,← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  rw [d.map_sum (fun j k => c j k • v j k)] at e
  obtain ⟨σ,_,w⟩ := IsLocalRing.exists_of_isUnit_sum e
  rw [d.map_smul_univ,smul_eq_mul] at w
  refine ⟨σ, ?_⟩
  rw [← Matrix.det_transpose]
  exact isUnit_of_mul_isUnit_right w

variable [Algebra R S] {t : R} {z : Sˣ} {x y : Gauge m C S}
local notation "ι" => algebraMap R S
local notation "ιM" => RingHom.mapMatrix (algebraMap R S)
local notation "ιG" => Gauge.map (algebraMap R S)

lemma facts [IsLocalRing R] (hd : r.down) (hi : Function.Injective ι)
    (hz : ι t = z.val)
    (h : r.Modifies z (Coset.mk R x) (Coset.mk R y)) :
    (∃ a, ιM a = matrix (x⁻¹*y) f) ∧
    ∀ a, ιM a = matrix (x⁻¹*y) f →
      (∃ σ, IsUnit (pick r a σ).det) ∧
      ∀ (u : Gauge m C R) σ, matrix u f = pick r a σ →
        Coset.mk R (x * ιG u * r.diag z) = Coset.mk R y := by
  obtain ⟨p,hp⟩ := (r.modifies_mk ..).mp h
  obtain ⟨q,hq⟩ := Coset.mk_eq_mk.mp hp.symm
  let a := (matrix p * r.shrink t * matrix q⁻¹) f
  have e : ιM a = matrix (x⁻¹*y) f := by
    unfold a
    rw [← MatFamily.map_apply,map_mul,map_mul,← matrix_map,← matrix_map,r.map_shrink,hz,
      ← r.matrix_shrinkUnit,← map_mul,← map_mul]
    rw [Step.diag,ite_eq_left hd] at hq
    apply congrArg (fun z => matrix z f)
    rw [map_inv,mul_inv_eq_iff_eq_mul,mul_assoc,hq,mul_assoc,inv_mul_cancel_left]
  refine ⟨⟨_,e⟩,?_⟩
  have w : matrix p f * r.shrink t f = a * matrix q f := by
    unfold a
    rw [← Pi.mul_apply, ← Pi.mul_apply,mul_assoc,matrix_inv_mul_matrix,mul_one]
  intro b hb
  obtain rfl : a = b := Matrix.ext fun i j => hi (Matrix.ext_iff.mpr (e.trans hb.symm) i j)
  refine ⟨pick_exists _ _ _ _ _ w, ?_⟩
  intro u σ hu
  have g : ∃ v : r.Edge t, v.src = p⁻¹*u := by
    apply (Step.Edge.exists_src_iff _).mpr
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    rw [map_mul,Pi.mul_apply,hu]
    change t ∣ (matrix p⁻¹ f * pick r a σ) i j
    rw [Matrix.mul_apply]
    simp only [pick,Matrix.of_apply,ite_eq_right hj]
    rw [← Matrix.mul_apply]
    unfold a
    rw [← Pi.mul_apply,← mul_assoc,← mul_assoc,matrix_inv_mul_matrix,one_mul,Pi.mul_apply]
    simp [Step.shrink,hi]
  obtain ⟨v,hv⟩ := g
  rw [eq_inv_mul_iff_mul_eq] at hv
  rw [← hv,map_mul,← mul_assoc,mul_assoc,
    (Step.across_iff_diag_map hi hz).mp v.across,
    ← mul_assoc,Coset.mk_mul_map,hp]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Pick
