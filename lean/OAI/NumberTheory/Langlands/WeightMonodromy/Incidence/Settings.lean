module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import OAI.NumberTheory.Langlands.PNT.Primes

/-!
# Arithmetic settings for Frobenius incidence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

variable {K P L : GField}

/-- A very conservative log-prime cutoff. -/
def horizon (K : GField) (R : ℝ) : ℝ :=
  (max R 1 + K.d + |log (NumberField.rootDiscr K)|) ^ 10

/-- List of primes needed. This includes primes in a distant range
used for auxiliary probes. -/
def need (K : GField) (R : ℝ) : Finset Nat.Primes :=
  PNT.primes.through (exp (horizon K R))

lemma need_mono (K : GField) : Monotone (need K) := by
  intro R S h
  apply PNT.primes.through_mono
  unfold horizon
  have h0 : 0 ≤ max R 1 := zero_le_one.trans (le_max_right ..)
  gcongr

lemma mem_need {R} {p : Nat.Primes} : p ∈ need K R ↔ log p.val ≤ horizon K R := by
  have hp : 0 < (p.val : ℝ) := PNT.primes.pos p
  rw [need, PNT.Size.mem_through, PNT.primes_q, log_le_iff_le_exp hp]

/-- A label set is regular if membership depends only on
the restriction to some subfield of controlled degree. -/
def RegularSet (L : GField) (R : ℝ) (S : Finset L.G) : Prop :=
  ∃ F : GField, ∃ h : F ≤ L, (F.d : ℝ) ≤ R ∧
    ∀ g g', GField.res h g = GField.res h g' → (g ∈ S ↔ g' ∈ S)

/-- Route builder. `lab` will be Galois group restriction,
or simply `id` when using all labels. -/
def route (r : Request K P) (bad : Finset Nat.Primes)
    (s : Scale) (lab : K.G → L.G) : Route r.V L.G where
  toScale := s
  n := r.world.n
  logP := r.world.L
  frob v := Equiv.mulLeft (lab ((r.place v).arFrob ℚ))
  active := {v | v.val.p ∉ bad ∧ r.world.L v ≤ 2 * s.R}

/-- Settings of the diagram request and incidence scale.
`b` is the constant for the restriction diagram's RR budget,
`c` the absolute threshold in the incidence theorem. -/
structure Ready (c b : ℝ) (r : Request K P)
    (bad : Finset Nat.Primes) (s : Scale) : Prop where
  request : r.Valid
  valid : s.Valid
  threshold : c ≤ s.R
  budget : b ≤ s.R
  anchor : log r.anchor.val ≤ s.R
  primes : need K s.R ⊆ r.primes
  unram : ∀ p, p ∉ bad → (FinPlace.ratEquiv.symm p).Unram K
  bad_anchor : r.anchor ∈ bad
  bad_card : (bad.card : ℝ) ≤ s.R

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
