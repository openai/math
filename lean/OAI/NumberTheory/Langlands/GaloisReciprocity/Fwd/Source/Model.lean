module

public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.PlacesRational
public import Mathlib.LinearAlgebra.Semisimple

/-!
# Arithmetic model data for the packet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open ArithmeticGeometry.Langlands

open Filter FRep

abbrev A := AlgClosure ℚ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n)
abbrev G := AbsGal ℚ
abbrev place (p : Nat.Primes) := FinPlace.ratEquiv.symm p
abbrev fr (p : Nat.Primes) := (place p).aFrob
abbrev IntegralMatrix (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (n : ℕ) :=
  G →* Mat n (integers K)

variable {ℓ : ℕ} [Fact ℓ.Prime]

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n k : ℕ}

abbrev big (τ : K →+* QpBar ℓ) (R : IntegralMatrix K n) :=
  ofMatrix (((τ.comp (integers K).subtype).mapMatrix).toMonoidHom.comp R)

/-- Reduction of the enlarged representation linearly recovers the reduced
matrix AND a constant. -/
def Expands [LocalFld K] (R : IntegralMatrix K n) (rep : ZpMatRep ℓ G (Fin k)) : Prop :=
  ∀ m : ℕ,
    ∃ (f : Mat k (ZMod (ℓ ^ m)) →+ Mat n (Word K m)) (s : Mat k (ZMod (ℓ ^ m)) →+ Word K m),
      ∀ g, f (rep.red m g) = (R g).map (Word.mk m) ∧ s (rep.red m g) = 1

end

def swell (w : ℕ) (p : Nat.Primes) : ℝ := Real.exp (((w : ℝ) / 2) * Real.log p.val)

abbrev raw (b : A) (L : Multiset A) : Multiset A := L.map (b * ·)

structure Notes (n : ℕ) (E : LField) (b : A) (L : Multiset A) : Prop where
  card : L.card = n
  invariant (g : A →+* A) (hg : ∀ x, g (E.emb x) = E.emb x) :
    (raw b L).map g = raw b L
  unit (σ : A →+* ℂ) : ∀ z ∈ L, ‖σ z‖ = 1
  integral : ∀ z ∈ L, IsIntegral ℤ (b * z)

/--
`σ` is the active complex embedding. For primes good for s:

* In `A`, `b` (positive under `σ`) removes weight: the raw nodes in `roots` have
  the form `b * z` where the tones `z` are the multiset `L`.
* `R` is the matrix model on n states; `rep` expands it (see `Expands`).
  There's Frobenius semisimplicity (`ss`) so we can use identities on `L`.
-/
structure Model (ℓ : ℕ) [Fact ℓ.Prime] where
  n : ℕ
  pos : 0 < n
  w : ℕ
  E : LField
  σ : A →+* ℂ
  i : ∃ x, σ (E.emb x) = Complex.I
  j : A →+* QpBar ℓ
  v : FinPlace E
  τ : PEmbedding ℓ v.Comp
  agree (x : E) : τ.val (algebraMap E v.Comp x) = j (E.emb x)
  R : IntegralMatrix v.Comp n
  k : ℕ
  rep : ZpMatRep ℓ G (Fin k)
  cont : rep.barRep.IsContinuous
  expands : Expands R rep
  b : Nat.Primes → A
  swell_eq (p) : σ (b p) = swell w p
  L : Nat.Primes → Multiset A
  notes (p) : Notes n E (b p) (L p)
  s : Signal
  valid : s.Valid
  spectrum : s.FiniteSpectrum
  pnt : PNT.HasPNT PNT.primes (fun p ↦ ‖s.rho p 1‖ ^ 2) (((n : ℝ) ^ 2)⁻¹)
  rho (p h) : n * s.rho p h = ((L p).map (fun z ↦ σ z ^ h)).sum
  cofin : s.good ∈ cofinite
  away {p : Nat.Primes} (hp : p ∈ s.good) : p.val ≠ ℓ
  unram {p : Nat.Primes} (hp : p ∈ s.good) : rep.barRep.UnramifiedAt (place p)
  roots {p : Nat.Primes} (hp : p ∈ s.good) :
    (big τ.val R).roots (fr p) = (L p).map (fun z ↦ j (b p * z))
  ss {p : Nat.Primes} (hp : p ∈ s.good) :
    Module.End.IsSemisimple ((big τ.val R).ρ (fr p))

namespace Model

variable (m : Model ℓ)

abbrev K := m.v.Comp
abbrev φ := algebraMap m.E m.K
abbrev α := m.σ.comp m.E.emb
abbrev bigR := big m.τ.val m.R

theorem unit {p z} (hz : z ∈ m.L p) : ‖m.σ z‖ = 1 :=
  (m.notes _).unit m.σ _ hz

theorem nz {p z} (hz : z ∈ m.L p) : z ≠ 0 := by
  intro e
  simpa [e] using m.unit hz

structure Valid [PeriodRings] : Prop where
  geo : m.rep.barRep.Geometric
  eff : m.rep.barRep.Effective

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
