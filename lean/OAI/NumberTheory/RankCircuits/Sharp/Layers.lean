module

public import OAI.NumberTheory.RankCircuits.WTag
public import OAI.NumberTheory.RankCircuits.Spectrum.Test

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open Spectrum NumberField

abbrev two : Nat.Primes := ⟨2, Nat.prime_two⟩

variable {K : Type} [Field K] [NumberField K]
         {S : Scene} {α : Type}

/-- Uniformizer layers. -/
structure Layers (ϖ : 𝓞 K) (r : ℕ) (w : World S two α) where
  /-- n-th layer inside spectral ring tensored with O. -/
  layer : ℕ → Ideal (Over K (W two w.M.A))
  top : layer 0 = ⊤
  anti : Antitone layer
  mul m n : layer m * layer n ≤ layer (m+n)
  stable n F U : IsCell U → ∀ x ∈ layer n, w.M.oe F U x ∈ layer n
  step n x :
    Over.ofR _ ϖ * x ∈ layer (n+1) ↔ x ∈ layer n
  two_mem : (2 : Over K (W two w.M.A)) ∈ layer r
  strict n x :
    x ∈ layer n → x^2 ∈ layer (2*n+1) → x ∈ layer (n+1)
  saturated x (n : ℕ) (hn : 0 < n) :
    (∀ i, (n : Over K (W two w.M.A)) * x ∈ layer i) → ∀ i, x ∈ layer i

  silence (f : α → 𝓞 K) :
    (∀ n F U, IsCell U → PosBand U → w.M.oe F U (w.signal f) ∈ layer n) ↔ w.Quiet f
  decode (k : ℕ) (f : α → 𝓞 K) :
    (∀ F U, IsCell U → PosBand U → w.M.oe F U (w.signal f) ∈ layer (k*r)) →
      (∀ a b, (2:𝓞 K)^k ∣ f a - f b → f a = f b) → w.Quiet f
  pad (f bit : α → 𝓞 K) (h : ∀ a, ϖ ∣ f a ∨ (2:𝓞 K) ∣ f a)
      (binary : ∀ a, bit a = 0 ∨ bit a = 1)
      (v : FinEmb K two) (b : Band) (hb : 2*b.a < b.b) :
    (∀ (F : Frame S), w.Tag F (F.slab b) v 1 (f+bit)) → w.Quiet bit

  quiet_const (σ : Type) (x : σ) : w.Quiet (fun _ ↦ x)
  quiet_pi {I : Type} {σ : I → Type} (f : α → ∀ i, σ i) :
    (∀ i, w.Quiet (fun a ↦ f a i)) → w.Quiet f

/-- Target local supply. -/
def Local : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∃ (ϖ : 𝓞 K) (r : ℕ), 0 < r ∧
      ∀ {S : Scene} {α : Type} [Finite α] (w : World S two α),
        w.Forward → Nonempty (Layers ϖ r w)

end Encoder

end OAI.NumberTheory.RankCircuits.Sharp
