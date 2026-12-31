module

public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Homogeneous projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG CategoryTheory Space QC
variable {k : Type} [CommRing k]
variable {A B : CommAlgCat.{0} k} {Y : Space k} {ι : Type}
open Polynomial

abbrev Form (Y : Space k) (ι : Type) := (unit (AffSpace Y ι)).Sec
def read (P : Form Y ι) (y : Y A) (z : ι → A) : A := P.eval (y, z)

lemma read_map (P : Form Y ι) (y : Y A) (z : ι → A) (φ : A ⟶ B) :
    φ (read P y z) = read P (Y.map φ y) (fun i => φ (z i)) :=
  P.naturality φ rfl

def Homogeneous (P : Form Y ι) (n : ℕ) : Prop :=
  ∀ {A} (y : Y A) (z : ι → A) (r : A), read P y (fun i => r * z i) = r ^ n * read P y z

abbrev polys (A : CommAlgCat.{0} k) := CommAlgCat.of k (Polynomial A)

def const (A : CommAlgCat.{0} k) : A ⟶ polys A :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A))

variable (P : Form Y ι) (y : Y A) (z : ι → A)

def orbit : Polynomial A := read P (Y.map (const A) y) (fun i => X * C (z i))

lemma subst (φ : polys A ⟶ B) :
    φ (orbit P y z) = read P (Y.map (const A ≫ φ) y)
      (fun i => φ (X * C (z i))) := by
  rw [Space.map_comp]
  exact read_map ..

lemma orbit_map (φ : A ⟶ B) :
    (orbit P y z).map φ.hom.toRingHom = orbit P (Y.map φ y) (fun i => φ (z i)) := by
  let ψ : polys A ⟶ polys B := CommAlgCat.ofHom (mapAlgHom φ.hom)
  change ψ (orbit ..) = _
  have eq : const A ≫ ψ = φ ≫ const B := by
    ext x : 2
    exact map_C (a := x) φ.hom.toRingHom
  rw [subst, eq, Space.map_comp]
  have eqX (x : A) : ψ (X * C x) = X * C (φ x) := by
    change Polynomial.map _ _ = _
    rw [Polynomial.map_mul, map_X, map_C]
    rfl
  simp only [eqX]
  rfl

def project (n : ℕ) : Form Y ι where
  eval v := (orbit P v.1 v.2).coeff n
  naturality := by
    intro A B v w φ e
    subst w
    exact (coeff_map _ _).symm.trans (congrArg (fun p => p.coeff n) (orbit_map _ _ _ φ))

lemma orbit_eval (r : A) :
    (orbit P y z).eval r = read P y (fun i => r * z i) := by
  let ψ : polys A ⟶ A := CommAlgCat.ofHom ((aeval r).restrictScalars k)
  change ψ (orbit ..) = _
  have eq : const A ≫ ψ = 𝟙 A := by
    ext x
    exact eval_C
  rw [subst, eq, Space.map_id]
  congr 1
  funext i
  change (X * C _).eval _ = _
  rw [eval_mul, eval_X, eval_C]

lemma orbit_rescale (r : A) :
    aeval (X * C r) (orbit P y z) = orbit P y (fun i => r * z i) := by
  let ψ : polys A ⟶ polys A := CommAlgCat.ofHom ((aeval (X * C r)).restrictScalars k)
  change ψ (orbit ..) = _
  have eq : const A ≫ ψ = const A := by
    ext x : 2
    exact aeval_C (X * C r) x
  rw [subst, eq]
  unfold orbit
  congr 1
  funext i
  change aeval (X * C r) (X * C _) = X * C _
  rw [map_mul, aeval_X, aeval_C, mul_assoc, map_mul]
  rfl

lemma coeff_rescale (g : Polynomial A) (r : A) (n : ℕ) :
    (aeval (X * C r) g).coeff n = r ^ n * g.coeff n := by
  induction g using Polynomial.induction_on' with
  | add g h ih jh => rw [map_add, coeff_add, coeff_add, ih, jh, mul_add]
  | monomial i a =>
    rw [aeval_monomial, mul_pow]
    change (C a * (X ^ i * C r ^ i)).coeff n = _
    rw [coeff_C_mul, ← map_pow, coeff_mul_C, coeff_X_pow, coeff_monomial]
    by_cases h : i = n
    · simp [h, mul_comm]
    · simp [h, Ne.symm h]

lemma homogeneous_project (n : ℕ) : Homogeneous (project P n) n := by
  intro A y z r
  change (orbit P y _).coeff n = _
  rw [← orbit_rescale, coeff_rescale]
  rfl

lemma read_project [IsDomain A] [Infinite A] {v : A} {n : ℕ}
    (h : ∀ r, read P y (fun i => r * z i) = r ^ n * v) :
    read (project P n) y z = v := by
  have e : orbit P y z = X ^ n * C v := by
    refine Polynomial.funext fun r => ?_
    rw [orbit_eval, h, eval_mul, eval_pow, eval_X, eval_C]
  change (orbit P y z).coeff n = _
  rw [e, coeff_mul_C]
  simp

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
