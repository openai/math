module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Trace
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Paired

/-!
# Module-level count/trace outputs

These outputs for *global test lattices* suffice for all panel counts/traces,
eventually by inclusion-exclusion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local

namespace Pat

/-- Choose the desired square root of the central scalar, with prescribed
reduction. Used when there is a unique choice. -/
def pick (p q : Primes) (s : ℤ) (e : Entry) : ℂ :=
  Classical.epsilon fun z =>
    Close p z s ∧ ∀ v, GLq.S (e.loc q) v = z^2 • v

/-- Sign constraints. Zero means no constraint. -/
abbrev Signs := Primes → ℤ

section Signed

variable {R : Type} [CommRing R]

/-- Compatibility conditions on a global test and sign constraints. -/
structure Signed (p : Primes) (t : Test R GLAd) (s : Signs) : Prop where
  tidy : t.H ≤ GLAd.Kp (p.val ^ 2)
  finite : (Function.support s).Finite
  sign (q) : s q ≠ 0 → s q ^ 2 = 1
  odd (q) : s q ≠ 0 → 2 < p.val
  tame : s p = 0
  iw (q) : s q ≠ 0 → ∀ g ∈ GLq.I q, GLAd.single q g ∈ t.ker
  /-- Structure is invariant under conjugation by W. -/
  conj (q) : s q ≠ 0 → ∀ h : t.H, ∃ k : t.H,
    h.val * GLAd.single q (GLq.W q) = GLAd.single q (GLq.W q) * k.val ∧
      t.ρ h = t.ρ k

/-- A kernel condition: fixed level away from Q, Iwahori at Q. -/
def Room (B : Primes → ℕ) (Q : Finset Primes) (t : Test R GLAd) : Prop :=
  ∀ g : GLAd, (∀ q, q ∉ Q → g q ∈ GLq.Kp q (B q)) →
    (∀ q ∈ Q, g q ∈ GLq.I q) → g ∈ t.ker

end Signed

/-- W constraints on the image of the global test. -/
def constraints (p : Primes) (s : Signs) (e : Entry) : Set (GLAd × ℂ) :=
  {z | ∃ q, s q ≠ 0 ∧ z = (GLAd.single q (GLq.W q), -pick p q (s q) e)}

/-- Multiplicity observed by the global test, with sign constraints. -/
def signedMult (p : Primes) (t : Test ℂ GLAd) (s : Signs) (e : Entry) : ℕ :=
  Module.finrank ℂ (t.Eigen e.gl (constraints p s e))

def chiToC {p : Primes} (F : CoeffField p) {u : ℕ} {J : Type} (χ : DChar p u J) :
    Lambda p u J (integers F) →+* ℂ :=
  (ιp p).toRingHom.comp (Lambda.eval χ).toRingHom

/-- Counts for global test lattices with equal reductions; traces at
auxiliary level with uniform nilpotence rate. -/
class GlobalStats : Prop where
  counts {p : Primes} {ρ : Res p} (hρ : ρ.Good) {t u : Test (OBar p) GLAd} {s : Signs}
    (ht : Signed p t s) (hu : Signed p u s)
    (he : t.map (IsLocalRing.residue _) = u.map (IsLocalRing.residue _)) :
    Paired ρ (signedMult p (t.map (oToC p)) s) (signedMult p (u.map (oToC p)) s)
  traces {p : Primes} {ρ : Res p} (hρ : ρ.Good) (F : CoeffField p)
    [FiniteDimensional ℚ_[p] F]
    (B : Primes → ℕ) (ha : ∀ᶠ q in cofinite, B q = 0) :
    ∃ L : ℕ → ℕ,
      ∀ {u : ℕ} {J : Type} [Finite J] {Q : Finset Primes}, p ∉ Q →
      ∀ (t : Test (Lambda p u J (integers F)) GLAd),
        Room B Q (t.map Lambda.aug.toRingHom) →
        ∀ s, Signed p t s →
        ∀ w, Traces F L Q ρ w (fun χ => signedMult p (t.map (chiToC F χ)) s)

section

variable {p : Primes} {R A : Type} [CommRing R] [CommRing A]
variable {t : Test R GLAd} {s : Signs}

theorem Signed.map (h : Signed p t s) (f : R →+* A) :
    Signed p (t.map f) s := by
  refine ⟨h.tidy, h.finite, h.sign, h.odd, h.tame, fun q hq g hg => ?_, fun q hq v => ?_⟩
  · exact t.ker_le_map_ker f (h.iw q hq g hg)
  obtain ⟨k,hg,e⟩ := h.conj q hq v
  exact ⟨k, hg, congrArg f.mapMatrix e⟩

theorem signed_zero (h : t.H ≤ GLAd.Kp (p.val ^ 2)) :
    Signed p t 0 := by
  constructor <;> simp [h]

end

end Pat
end OAI.NumberTheory.Transcendence.Modularity
