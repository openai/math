module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Encoding the arithmetic readings

The matrix encoder is the finite-level representation. The certificate
(separate file) says that it is the reduction of a single, effective
geometric representation. Which readings it can encode is stated
independently of that certificate.

The argument of an encoded reading is a finite Galois label in the ordinary
convention. So applications to arithmetic price splitting must remember
that a compact slot label l gets charged to `Realizes k A` when the
reading is `A (label l)⁻¹` (inverse inside the argument).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Reel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (ℓ : Nat.Primes)

/-- Finite-level reduction data. -/
structure Encoder where
  n : ℕ
  ρ (k) : C.A k →* Matrix (Fin n) (Fin n) (ZMod (ℓ.val ^ k))

namespace Encoder

variable {C ℓ} {B : Type*} [AddCommMonoid B]

/-- Certified reading: function expressed by a single additive output map. -/
def Realizes (S : C.Encoder ℓ) (k) (A : C.A k → B) : Prop :=
  ∃ L : Matrix (Fin S.n) (Fin S.n) (ZMod (ℓ.val ^ k)) →+ B,
    ∀ g, A g = L (S.ρ k g)

namespace Realizes

variable {S : C.Encoder ℓ} {k} {A A' : C.A k → B}

lemma map {B' : Type*} [AddCommMonoid B'] (h : S.Realizes k A) (f : B →+ B') :
    S.Realizes k (fun g => f (A g)) := by
  obtain ⟨L, r⟩ := h
  exact ⟨f.comp L, fun g => congrArg f (r g)⟩

lemma zero : S.Realizes k (fun _ => (0 : B)) :=
  ⟨0, fun _ => rfl⟩

lemma add (h : S.Realizes k A) (h' : S.Realizes k A') :
    S.Realizes k (fun g => A g + A' g) := by
  obtain ⟨L, r⟩ := h
  obtain ⟨L', r'⟩ := h'
  exact ⟨L + L', fun g => congrArg₂ _ (r g) (r' g)⟩

lemma shift (h : S.Realizes k A) (a b : C.A k) :
    S.Realizes k (fun g => A (a * g * b)) := by
  obtain ⟨L, r⟩ := h
  exact ⟨{ toFun M := L (S.ρ k a * M * S.ρ k b)
           map_zero' := by simp
           map_add' := by simp [mul_add, add_mul] },
    by intro g; simp [r]⟩

lemma pi {ι : Type*} {B : ι → Type*} [∀ i, AddCommMonoid (B i)]
    {A : C.A k → ∀ i, B i} (h : ∀ i, S.Realizes k (fun g => A g i)) :
    S.Realizes k A := by
  choose L r using h
  exact ⟨AddMonoidHom.pi L, fun g => funext fun i => r i g⟩

lemma matrix {m n : Type*} {A : C.A k → Matrix m n B}
    (h : ∀ i j, S.Realizes k (fun g => A g i j)) : S.Realizes k A :=
  pi (B := fun _ => n → B) fun i => pi (h i)

end Realizes
end Encoder
end OAI.NumberTheory.Langlands.Reel
