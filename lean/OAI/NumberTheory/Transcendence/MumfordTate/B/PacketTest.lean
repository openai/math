module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketScreen
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Discrepancy test (§B)

This is the format of a would-be discrepancy, after Tate twisting and
lifting to a measured system. A fixed package, independently of packet
level and other station parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix

abbrev Windows := Unit ⊕ Unit

def Windows.equiv (U : Type) : Windows ⊕ U ≃ Axes U :=
  Equiv.sumAssoc ..

def Windows.row {U : Type} (i : Windows) : Axes U :=
  Windows.equiv U (.inl i)

/-- Disagreement and reference. -/
def readings {R : Type} [One R] (x : R) : Windows → R :=
  Sum.elim (fun _ => x) (fun _ => 1)

structure Test (p : ℕ) [Fact p.Prime]
    (T U : Type) [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] where
  S : Screen T U
  r : ℕ
  pos : 0 < r
  even : Even r
  v : T → ℤ
  K : Matrix T T ℤ
  A : ℂ
  ne : A ≠ 0
  α : ℂ
  c : ℤ_[p]
  apart : ¬∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = α

variable {p : ℕ} [Fact p.Prime] {T U : Type}
variable [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]
variable (u : Test p T U)

namespace Test

abbrev W : Warp T U := u.S.warp u.r

variable (R : Type) [CommRing R]

def vec : T → R := Int.castRingHom R ∘ u.v

def ker : Matrix T T R := u.K.map (Int.castRingHom R)

def rows [Algebra ℚ R] : Matrix Windows T R :=
  (u.S.Q R).submatrix Windows.row id

lemma map_vec {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    f ∘ u.vec R = u.vec S :=
  funext fun _ => map_intCast ..

lemma map_ker {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (u.ker R).map f = u.ker S :=
  Matrix.ext fun i j => map_intCast f (u.K i j)

variable {R}

/-- Archimedean comparison and kernel. -/
structure Arch (P : Matrix T T ℂ) : Prop where
  reads : u.rows ℂ *ᵥ (P *ᵥ u.vec ℂ) = u.A • readings u.α
  kills : u.rows ℂ * P * u.ker ℂ = 0

/-- Transport by a Galois element with cyclotomic value χ. -/
def Carries (ρ : Matrix T T R) (χ : R) : Prop :=
  ∃ w : T → R, ρ *ᵥ u.vec R = χ ^ u.r • u.vec R + u.ker R *ᵥ w

/-- p-adic reading in a realization with period ring R. -/
def Reads [Algebra ℚ R] (P : Matrix T T R) (j : ℚ_[p] →+* R) (t : R) : Prop :=
  u.rows R *ᵥ (P *ᵥ u.vec R) = t ^ u.r • readings (j u.c)

end Test

section
variable {R S m n : Type} [CommRing R] [CommRing S] (f : R →+* S)

lemma cast_mulVec [Fintype n] (P : Matrix m n R) (v : n → R) :
    f ∘ (P *ᵥ v) = P.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec P v)

lemma cast_vadd (v w : n → R) : f ∘ (v + w) = f ∘ v + f ∘ w :=
  funext fun _ => map_add ..

lemma cast_vsub (v w : n → R) : f ∘ (v - w) = f ∘ v - f ∘ w :=
  funext fun _ => map_sub ..

lemma cast_vsmul (x : R) (v : n → R) : f ∘ (x • v) = f x • (f ∘ v) :=
  funext fun i => map_mul f x (v i)

variable {u}

lemma Test.Carries.map {ρ : Matrix T T R} {χ : R} (h : u.Carries ρ χ) :
    u.Carries (ρ.map f) (f χ) := by
  obtain ⟨w, hw⟩ := h
  have := congrArg (f ∘ ·) hw
  rw [cast_mulVec, cast_vadd, cast_vsmul, cast_mulVec, map_pow,
    Test.map_vec, Test.map_ker] at this
  exact ⟨_, this⟩

end

end OAI.NumberTheory.Transcendence.MumfordTate.B
