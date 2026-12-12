module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open CategoryTheory Filter

@[ext]
structure Vertex (n : ℕ) where
  isEnd : Finset (Fin n)
  deriving DecidableEq

namespace Vertex

variable {n : ℕ}

/-- The vertex with no endpoint: entire annulus in every direction. -/
def full (n : ℕ) : Vertex n := ⟨∅⟩

@[ext]
structure Face (a b : Vertex n) where
  shift : Finset (Fin n)
  le : a.isEnd ⊆ b.isEnd
  sub : shift ⊆ b.isEnd \ a.isEnd

def comp {a b c : Vertex n} (f : Face a b) (g : Face b c) : Face a c :=
  ⟨f.shift ∪ g.shift, f.le.trans g.le, by
    intro i hi
    rw [Finset.mem_sdiff]
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (f.sub h)
      exact ⟨g.le h₁,h₂⟩
    · obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (g.sub h)
      exact ⟨h₁,fun hi' => h₂ (f.le hi')⟩⟩

instance : SmallCategory (Vertex n) where
  Hom := Face
  id _ := ⟨∅, le_rfl, Finset.empty_subset _⟩
  comp := comp
  id_comp _ := Face.ext (Finset.empty_union _)
  comp_id _ := Face.ext (Finset.union_empty _)
  assoc _ _ _ := Face.ext (Finset.union_assoc ..)

instance : Finite (Vertex n) :=
  Finite.of_injective _ (fun _ _ => Vertex.ext)
instance (a b : Vertex n) : Finite (a ⟶ b) :=
  Finite.of_injective Face.shift (fun _ _ => Face.ext)

end Vertex

/-- Directions: none for base, some i for torus. -/
abbrev Dir (n : ℕ) := Option (Fin n)

structure Box (n : ℕ) where
  R : Vertex n → Type
  [commRing (a) : CommRing (R a)]
  [alg (a) : Algebra ℚ (R a)]
  face {a b} : (a ⟶ b) → R a →+* R b
  face_id {a} (x : R a) : face (𝟙 a) x = x
  face_comp {a b c} (f : a ⟶ b) (g : b ⟶ c) (x : R a) :
    face (f ≫ g) x = face g (face f x)
  D {a} : Dir n → Derivation ℚ (R a) (R a)
  commute {a} (i k : Dir n) (x : R a) :
    D i (D k x) = D k (D i x)
  D_face {a b} (f : a ⟶ b) (x : R a) (i : Fin n) :
    D (some i) (face f x) = face f (D (some i) x)
  D_face_base {a b} (f : a ⟶ b) (x : R a) :
    D none (face f x) = face f
      (D none x + ∑ i ∈ Vertex.Face.shift f, D (some i) x)
  /-- [q^j] on the torus-constant term. -/
  res {a} : ℕ → (R a →+ ℚ)
  res_face {a b} (f : a ⟶ b) (j : ℕ) (x : R a) : res j (face f x) = res j x
  res_torus {a} (j : ℕ) (x : R a) (i : Fin n) : res j (D (some i) x) = 0
  res_base {a} (j : ℕ) (x : R a) : res j (D none x) = j * res j x

  phi {a} : Nat.Primes → R a →+* R a
  phi_face {a b} (p : Nat.Primes) (f : a ⟶ b) (x : R a) :
    phi p (face f x) = face f (phi p x)
  D_phi {a} (p : Nat.Primes) (i : Dir n) (x : R a) :
    D i (phi p x) = (p : ℕ) * phi p (D i x)
  res_phi {a} (p : Nat.Primes) (j : ℕ) (x : R a) :
    res (p * j) (phi p x) = res j x
  O : Nat.Primes → (a : Vertex n) → Subring (R a)
  integral {a} (x : R a) : ∀ᶠ p in cofinite, x ∈ O p a
  rat_mem {a} (p : Nat.Primes) (x : ℚ) (hx : padicNorm p x ≤ 1) :
    algebraMap ℚ _ x ∈ O p a
  face_mem {a b} (p : Nat.Primes) (f : a ⟶ b) {x : R a} :
    x ∈ O p a → face f x ∈ O p b
  D_mem {a} (p : Nat.Primes) (i : Dir n) {x : R a} :
    x ∈ O p a → D i x ∈ O p a
  res_mem {a} (p : Nat.Primes) (j : ℕ) {x : R a} :
    x ∈ O p a → padicNorm p (res j x) ≤ 1
  phi_mod {a} (p : Nat.Primes) {x : R a} :
    x ∈ O p a → ∃ y ∈ O p a, phi p x = x ^ p.val + (p : ℕ) * y

attribute [instance] Box.commRing Box.alg

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
