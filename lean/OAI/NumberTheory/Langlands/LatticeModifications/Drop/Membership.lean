module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Extension
import OAI.NumberTheory.Langlands.LatticeModifications.Drop.Generic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.WittVector.Complete

/-!
# Membership and tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drop

open AG Function

open WittVector

variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ}

local notation "W" => WittVector p
local notation "T" => teichmuller p
local notation "V" R => Fin n → WittVector p R

variable {R : Type} [CommRing R]
variable {S : Type} [CommRing S]

lemma pow_dvd [ZeroCast R p] [PerfectRing R p] (x : W R) (d : ℕ) :
    (p : W R) ^ d ∣ x ↔ ∀ i < d, x.coeff i = 0 := by
  nontriviality R
  have := ZeroCast.charP R p
  rw [← Ideal.mem_span_singleton, mem_span_p_pow_iff_le_coeff_eq_zero]

private lemma vec_test [ZeroCast R p] [PerfectRing R p] {d : ℕ}
    (M : Matrix (Fin n) (Fin n) (W R)) (h : Associated M.det ((p : W R)^d)) (v : V R) :
    (∃ w, M.mulVec w = v) ↔ ∀ i j, j < d → (M.adjugate.mulVec v i).coeff j = 0 := by
  simp_rw [← pow_dvd, ← h.dvd_iff_dvd_left]
  constructor
  · rintro ⟨w, rfl⟩ i
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact dvd_mul_right _ _
  intro e
  choose w hw using e
  have e : M.adjugate.mulVec v = M.det • w := funext hw
  apply congrArg M.mulVec at e
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at e
  refine ⟨w, ?_⟩
  nontriviality R
  have := ZeroCast.charP R p
  have reg : IsLeftRegular (p : W R) := by
    intro a b eq
    exact sub_eq_zero.mp (eq_zero_of_p_mul_eq_zero _
      (by rw [mul_comm, mul_sub]; exact sub_eq_zero.mpr eq))
  have det : IsLeftRegular M.det := by
    obtain ⟨u, eq⟩ := h.symm
    rw [← eq]
    exact (reg.pow _).mul (u.isUnit.isRegular.1)
  exact funext fun i ↦ det (congrFun e.symm i)

lemma go_mulVec (f : R →+* S) (M : Matrix (Fin n) (Fin n) (W R)) (v : V R) :
    go f (M.mulVec v) = (M.map (WittVector.map f)).mulVec (go f v) :=
  funext (RingHom.map_mulVec _ _ _)

lemma go_surjective {f : R →+* S} (hf : Surjective f) :
    Surjective (go (p := p) (n := n) f) := by
  intro v
  choose b hb using fun i j ↦ hf ((v i).coeff j)
  exact ⟨fun i ↦ .mk' (b i), funext fun i ↦ WittVector.ext (hb i)⟩

lemma belongs_test [ZeroCast S p] [PerfectRing S p] {d : ℕ}
    (M : Matrix (Fin n) (Fin n) (W R)) (h : Associated M.det ((p : W R)^d))
    (v : V R) (f : R →+* S) :
    Belongs M f (go f v) ↔ ∀ i j, j < d → f ((M.adjugate.mulVec v i).coeff j) = 0 := by
  have ha := h.map (WittVector.map f)
  rw [map_pow, map_natCast, RingHom.map_det] at ha
  rw [Belongs, vec_test (M.map _) ha, show (M.map (WittVector.map f)).adjugate =
    M.adjugate.map (WittVector.map f) from (RingHom.map_adjugate ..).symm, ← go_mulVec]
  rfl

lemma perfect_geo (E : Type) [Field E] [IsAlgClosed E] [ZeroCast E p] :
    PerfectRing E p :=
  have := ZeroCast.charP E p
  PerfectField.toPerfectRing p

/-- The module defined by Belongs. -/
def cols (M : Matrix (Fin n) (Fin n) (W R)) (f : R →+* S) :
    Submodule (W S) (V S) :=
  (M.map (WittVector.map f)).mulVecLin.range

lemma cols_large (M : Matrix (Fin n) (Fin n) (W R)) {d : ℕ}
    (h : Associated M.det ((p : W R)^d)) (f : R →+* S) (v : V S)
    (hv : ∀ i, (p : W S)^d ∣ v i) : v ∈ cols M f := by
  let N := M.map (WittVector.map f)
  have ha := h.map (WittVector.map f)
  rw [RingHom.map_det, map_pow, map_natCast] at ha
  choose w hw using fun i ↦ ha.dvd.trans (hv i)
  refine ⟨N.adjugate.mulVec w, ?_⟩
  change N.mulVec _ = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact funext fun i ↦ (hw i).symm

open Ideal

lemma perfect_quotient [ZeroCast R p] [PerfectRing R p]
    {J : Ideal R} (hJ : J.IsRadical) : PerfectRing (R ⧸ J) p := by
  cases subsingleton_or_nontrivial (R ⧸ J)
  · exact ⟨bijective_of_subsingleton _⟩
  have := (isRadical_iff_quotient_reduced _).mp hJ
  have := ZeroCast.algebra R (R ⧸ J) p
  have := ZeroCast.charP (R ⧸ J) p
  refine PerfectRing.ofSurjective _ _ (fun x ↦ ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := (pfrobEquiv R p).surjective a
  exact ⟨_, (map_pow _ b p).symm⟩

variable {A : Type} [CommRing A]
variable {B : Type} [CommRing B]
variable [Algebra A B]
variable {d : ℕ} {M : Matrix (Fin n) (Fin n) (WittVector p B)}

lemma Good.solve [ZeroCast B p] [PerfectRing B p]
    {I : Ideal A} {v : V A} (h : Good M I v) (m : Form A d M)
    {Q : Ideal B} (hQ : Q.IsRadical) (le : I ≤ Q.comap (algebraMap A B)) :
    ∃ w : V B, Close Q (M.mulVec w) (go (algebraMap A B) v) := by
  have := perfect_quotient (p := p) hQ
  have := ZeroCast.algebra B (B ⧸ Q) p
  suffices Belongs M (Ideal.Quotient.mk Q)
      (go (Ideal.Quotient.mk Q) (go (algebraMap A B) v)) by
    obtain ⟨w, hw⟩ := this
    obtain ⟨u, rfl⟩ := go_surjective Ideal.Quotient.mk_surjective w
    exact ⟨u, (go_mulVec ..).trans hw⟩
  apply (belongs_test M m.det _ _).mpr
  intro i j hj
  rw [Ideal.Quotient.eq_zero_iff_mem, ← radical_eq_iff.mpr hQ, radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨le', hp⟩
  apply geometric p P
  intro E _ _ _ e _
  have := ZeroCast.algebra B E p
  have := perfect_geo (p := p) E
  rw [← e]
  apply (belongs_test M m.det _ _).mp _ i j hj
  refine h (algebraMap B E) fun a ha ↦ ?_
  exact (show algebraMap A B a ∈ RingHom.ker (algebraMap B E) from e.symm ▸ le' (le ha))

/-- Sufficient to test at a single geometric point over the generic point. -/
lemma good_of_geo [ZeroCast B p] [Algebra.IsIntegral A B] (m : Form A d M)
    {E : Type} [Field E] [IsAlgClosed E] (x : B →+* E)
    (v : V A) (hv : Belongs M x (go (x.comp (algebraMap A B)) v)) :
    Good M (RingHom.ker (x.comp (algebraMap A B))) v := by
  intro F _ _ y hy
  obtain ⟨z, hz, le⟩ := lift_geo (y.comp (algebraMap A B)) (RingHom.ker x) hy
  apply m.constant z y hz
  rw [← hz]
  have := ZeroCast.map p x
  have := ZeroCast.map p z
  have := perfect_geo (p := p) E
  have := perfect_geo (p := p) F
  apply (belongs_test M m.det (go (algebraMap A B) v) z).mpr
  intro i j hj
  exact le ((belongs_test M m.det (go (algebraMap A B) v) x).mp hv i j hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Drop
