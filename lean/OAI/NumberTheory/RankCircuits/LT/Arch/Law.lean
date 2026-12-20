module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Hall
public import OAI.NumberTheory.RankCircuits.LT.Arch.Auxiliary
public import OAI.NumberTheory.RankCircuits.LT.Finite.Hinge
public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

/-!
# Archimedean matching and annihilation laws

Interface; later proved via moments and a polynomial construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {K : Type} [Field K] [NumberField K]

/-- Neighborhoods to impose right invariance at bad places. -/
structure Windows (K : Type) [Field K] [NumberField K] where
  atPlace : ∀ (p : Nat.Primes) (v : Spot K (some p)), Set (GL2 v.F)
  nhds : ∀ p v, atPlace p v ∈ 𝓝 1

/-- A finite formal combination of instructions, with real coefficients. -/
structure Chimes (ι : Type) where
  len : ℕ
  coeff : Fin len → ℝ
  exponent : Fin len → ℕ
  plays : Fin len → List (ι × Knob)

namespace Chimes

variable {ι : Type} {p : Nat.Primes}

def response (b : Chimes ι) : ℂ := ∑ j, (b.coeff j : ℂ) * (-2) ^ b.exponent j

/-- Selfadjoint part. -/
def beat (v : Spot K (some p)) : Amp (GL2 (Ade K)) :=
  (2:ℂ)⁻¹ • (v.T + star v.T)

def total (b : Chimes ι) (r : ι → Spot K none) (v : Spot K (some p)) :
    Amp (GL2 (Ade K)) :=
  ∑ j, (b.coeff j : ℂ) • (beat v ^ b.exponent j *
    ((b.plays j).map (fun i ↦ i.2.ade (r i.1))).prod)

/-- The total kills left parabolic invariant functions with selected
central and right invariances. -/
def Mutes (b : Chimes ι) (S : Set Nat.Primes) (w : Windows K) (Z : Set (Ade K)ˣ)
    (r : ι → Spot K none) (v : Spot K (some p)) : Prop :=
  ∀ f : GL2 (Ade K) → ℂ, Continuous f →
    (∀ u g, f (upper u * g) = f g) →
    (∀ x : Kˣ, ∀ g, f (diagA (Ade.diagU x) * g) = f g) →
    (∀ z ∈ Z, ∀ g, f (scalar z * g) = f g) →
    (∀ k ∈ v.ballG, ∀ g, f (g * v.place.postG k) = f g) →
    (∀ q ∈ S, ∀ y : Spot K (some q), ∀ k ∈ y.iw, ∀ g, f (g * y.place.postG k) = f g) →
    (∀ q ∉ S, ∀ y : Spot K (some q), ∀ k ∈ w.atPlace q y, ∀ g, f (g * y.place.postG k) = f g) →
    (b.total r v).act f = 0

end Chimes

class Law : Prop where
  match_nonsplit {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (w : Spot E none) (v : Spot F none)
      (e : w.under t.i = v) (ns : ¬ t.Split v) (l : List Knob) :
    t.Matches (l.map (·.ade w)).prod (l.map (·.ade v)).prod
  annihilate {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (t : Flight F E) (ac : AllComplex E) (S : Set Nat.Primes) (co : S ∈ Filter.cofinite)
      (goodF : ∀ p ∈ S, Good F p) (goodE : ∀ p ∈ S, Good E p)
      (P : ∀ p : Nat.Primes, Spot E (some p) → Prop) (aux : t.Aux S P)
      (wE : Windows E) (wF : Windows F) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ b : Chimes (Spot E none), b.response ≠ 0 ∧
        b.Mutes S wE univ id w ∧
        b.Mutes S wF (range t.NAU) (Spot.under t.i) (w.under t.i)

end Arch
end OAI.NumberTheory.RankCircuits.LT
