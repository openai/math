module

import Mathlib.Topology.Algebra.Group.Units

public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Integral realization of an operator family

Building blocks for treating systems of *adelic* Galois representations.

* `ZHat.std p`: composition of the p-adic projection with the fixed complex embedding.
* `realize ρ p`: matrices of an integral representation over ℂ.
* `Integralizable`: an operator family indexed by primes and group elements
  comes from a continuous integral representation in some rational frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Arith.Local Matrix Topology

namespace ZHat

/-- The p-adic coordinate followed by the complex embedding. -/
def std (p : Nat.Primes) : ZHat →+* ℂ :=
  (stdEmbInt p.val).comp (proj p)

lemma std_apply (p : Nat.Primes) (x : ZHat) : std p x = stdEmbInt p.val (x p) := rfl

lemma std_eq (p : Nat.Primes) (x y : ZHat) : std p x = std p y ↔ x p = y p :=
  (stdEmbInt_injective _).eq_iff

lemma eq_of_std {x y : ZHat} (h : ∀ p, std p x = std p y) : x = y :=
  funext (fun p => (std_eq ..).mp (h p))

lemma matrix_eq_of_std {m n : Type*} {A B : Matrix m n ZHat}
    (h : ∀ p, A.map (std p) = B.map (std p)) : A = B :=
  Matrix.ext fun i j => eq_of_std fun p => congrArg (fun M => M i j) (h p)

end ZHat

lemma continuous_units_iff_of_compact {X R : Type*} [TopologicalSpace X]
    [Monoid R] [TopologicalSpace R] [CompactSpace R] [T2Space R] [ContinuousMul R]
    {f : X → Rˣ} :
    Continuous f ↔ Continuous (fun x => (f x).val) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding.continuous_iff

lemma matrix_compactSpace {m n R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (Matrix m n R) :=
  inferInstanceAs (CompactSpace (m → n → R))

attribute [local instance] matrix_compactSpace

variable {n : Type*} [DecidableEq n] [Fintype n]

lemma ZHat.continuous_gl_iff {X : Type*} [TopologicalSpace X] {f : X → GL n ZHat} :
    Continuous f ↔ Continuous (fun x => (f x).val) :=
  continuous_units_iff_of_compact

lemma ZHat.continuous_gl_iff' {X : Type*} [TopologicalSpace X] {f : X → GL n ZHat} :
    Continuous f ↔ ∀ i j, Continuous (fun x => (f x).val i j) := by
  rw [ZHat.continuous_gl_iff]
  exact ⟨fun h i j => h.matrix_elem i j, continuous_matrix⟩

variable {G : Type*} [Group G]

/-- Transport adelic integral matrices to ℂ at a prime. -/
def realize (ρ : G →* GL n ZHat) (p : Nat.Primes) : G →* GL n ℂ :=
  (GeneralLinearGroup.map (ZHat.std p)).comp ρ

lemma realize_apply (ρ : G →* GL n ZHat) (p : Nat.Primes) (g : G) :
    realize ρ p g = GeneralLinearGroup.map (ZHat.std p) (ρ g) := rfl

lemma realize_val (ρ : G →* GL n ZHat) (p : Nat.Primes) (g : G) :
    (realize ρ p g).val = (ρ g).val.map (ZHat.std p) := rfl

lemma realize_ext {ρ τ : G →* GL n ZHat} (h : ∀ p g, realize ρ p g = realize τ p g) :
    ρ = τ :=
  MonoidHom.ext fun g => Units.ext (ZHat.matrix_eq_of_std fun p => congrArg Units.val (h p g))

variable [TopologicalSpace G]

/-- Existence of a continuous integral representation after a rational basis change. -/
def Integralizable (T : Nat.Primes × G → GL n ℂ) : Prop :=
  ∃ (ρ : G →* GL n ZHat) (b : GL n ℚ), Continuous ρ ∧
    ∀ p g, T (p, g) = GeneralLinearGroup.map (algebraMap ℚ ℂ) b * realize ρ p g *
      (GeneralLinearGroup.map (algebraMap ℚ ℂ) b)⁻¹

namespace Integralizable

variable {T : Nat.Primes × G → GL n ℂ}

lemma of_realize (ρ : G →* GL n ZHat) (hc : Continuous ρ)
    (h : ∀ p g, T (p, g) = realize ρ p g) : Integralizable T :=
  ⟨ρ, 1, hc, by simp [h]⟩

lemma mul (h : Integralizable T) (p : Nat.Primes) (g g' : G) :
    T (p, g * g') = T (p, g) * T (p, g') := by
  obtain ⟨ρ, b, _, h⟩ := h
  simp [h, mul_assoc]

lemma one (h : Integralizable T) (p : Nat.Primes) :
    T (p, 1) = 1 := by
  obtain ⟨ρ, b, _, h⟩ := h
  simp [h]

def hom (h : Integralizable T) (p : Nat.Primes) : G →* GL n ℂ where
  toFun g := T (p, g)
  map_one' := h.one p
  map_mul' := h.mul p

lemma inv (h : Integralizable T) (p : Nat.Primes) (g : G) :
    T (p, g⁻¹) = (T (p, g))⁻¹ :=
  map_inv (h.hom p) g

lemma comp (h : Integralizable T) {H : Type*} [Group H] [TopologicalSpace H]
    (f : H →* G) (hf : Continuous f) : Integralizable (fun x => T (x.1, f x.2)) := by
  obtain ⟨ρ, b, hc, h⟩ := h
  exact ⟨ρ.comp f, b, hc.comp hf, fun p g => h p (f g)⟩

end Integralizable

lemma exists_realize_of_matrix (T : Nat.Primes × G → GL n ℂ)
    (hm : ∀ p g g', T (p, g * g') = T (p, g) * T (p, g'))
    (A : G → Matrix n n ZHat) (hc : Continuous A)
    (ha : ∀ p g, (A g).map (ZHat.std p) = (T (p, g)).val) :
    ∃ ρ : G →* GL n ZHat, Continuous ρ ∧ ∀ p g, T (p, g) = realize ρ p g := by
  have ho p : T (p, 1) = 1 :=
    mul_left_cancel (a := T (p, 1)) (by rw [← hm, mul_one, mul_one])
  have h1 : A 1 = 1 :=
    ZHat.matrix_eq_of_std (fun p => by rw [ha, ho]; simp)
  have hmul g g' : A (g * g') = A g * A g' :=
    ZHat.matrix_eq_of_std (fun p => by rw [Matrix.map_mul, ha, ha, ha, hm]; rfl)
  exact ⟨MonoidHom.toHomUnits ⟨⟨A, h1⟩, hmul⟩, ZHat.continuous_gl_iff.mpr hc,
    fun p g => Units.ext (ha p g).symm⟩

lemma exists_realize_of_local (T : Nat.Primes × G → GL n ℂ)
    (hm : ∀ p g g', T (p, g * g') = T (p, g) * T (p, g'))
    (hloc : ∀ p : Nat.Primes, ∃ A : G → Matrix n n ℤ_[p.val], Continuous A ∧
      ∀ g, (A g).map (stdEmbInt _) = (T (p, g)).val) :
    ∃ ρ : G →* GL n ZHat, Continuous ρ ∧ ∀ p g, T (p, g) = realize ρ p g := by
  choose A hc ha using hloc
  apply exists_realize_of_matrix T hm (fun g => Matrix.of (fun i j p => A p g i j))
  · exact continuous_matrix (fun i j => continuous_pi (fun p => (hc p).matrix_elem i j))
  · exact fun p g => ha p g

lemma Integralizable.local_matrix {T : Nat.Primes × G → GL n ℂ} (h : Integralizable T)
    (p : Nat.Primes) :
    ∃ A : G → Matrix n n ℚ_[p.val], Continuous A ∧
      ∀ g, (A g).map (stdEmb _) = (T (p, g)).val := by
  obtain ⟨ρ, b, hc, h⟩ := h
  let B := GeneralLinearGroup.map (algebraMap ℚ ℚ_[p.val]) b
  let f := PadicInt.Coe.ringHom.comp (ZHat.proj p)
  have hf : Continuous f := continuous_subtype_val.comp (ZHat.continuous_proj p)
  refine ⟨fun g => B.val * (ρ g).val.map f * B⁻¹.val, ?_, ?_⟩
  · exact (continuous_const.mul (continuous_matrix (fun i j =>
      hf.comp (ZHat.continuous_gl_iff'.mp hc i j)))).mul continuous_const
  · intro g
    have hB : GeneralLinearGroup.map (stdEmb _) B =
        GeneralLinearGroup.map (algebraMap ℚ ℂ) b := by
      ext i j
      change stdEmb p.val (algebraMap _ _ (b i j)) = algebraMap _ _ (b i j)
      simp
    rw [h, Matrix.map_mul, Matrix.map_mul, ← hB, ← map_inv]
    rfl

lemma Integralizable.continuous {T : Nat.Primes × G → GL n ℂ} (h : Integralizable T)
    {ρ : G →* GL n ZHat} (hρ : ∀ p g, T (p, g) = realize ρ p g) :
    Continuous ρ := by
  rw [ZHat.continuous_gl_iff']
  intro i j
  refine continuous_pi (fun p => continuous_induced_rng.mpr ?_)
  obtain ⟨A, hc, ha⟩ := h.local_matrix p
  refine (hc.matrix_elem i j).congr (fun g => (stdEmb p.val).injective ?_)
  exact congrArg (fun M => M i j) ((ha g).trans (congrArg Units.val (hρ p g)))

end OAI.NumberTheory.Transcendence
