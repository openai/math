module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateSequences
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScoreTests

/-!
# Counters

Foundations for *p-adic Schanuel* §8 deterministic reductions.

* `Tall`: input format.
* `Counter`: a piece of the finite numerical instructions.
  Two tests, with positive and negative sign. At a fixed strike we will use
  their difference to read a call for the approximants exactly (in the cloud limit).
* `Counter.Fit`: output format **and** propagation of two budgets,
  allowing separate budgets for overall and for seed.
* `Stove`: evaluation data at one place. The same instructions can be used at
  any stove. The comparison between stoves will require successful evaluation
  of the gates and comparison of the readings of the tests.

At cut protocol level, instructions include the tests and scores. At evaluation
stage one also uses (fixed) scoring rules `ρ` to turn scores into local field
scalars (see Regatta). They might as well be prescribed globally per place.

Signal distances / convention: use the geometry's `dist` divided by
the current signal unit R; see `Skip.Signal`. A further factor `√2`
in the manuscript does not affect comparisons of these distances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open PeriodBounds Filter

/-- Using a `Level` matching these metric units at a given cloud index. -/
structure EvaluationScale.Matches {ι : Type} (d : EvaluationScale ι) (b : ι) (l : Level) : Prop where
  k : l.k = d.k
  R : l.R = d.R
  lam : l.lam = d.step b

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

namespace Race

/-- Format bound as input to the deterministic cut protocol.
Logs of dimensions as controlled by `crew`. -/
structure Tall (r : Race I J K) (d : EvaluationScale ℕ) (N : ℕ) : Prop where
  cardI : Fintype.card I ≤ N
  cardJ : Fintype.card J ≤ N
  depth : r.depth ≤ N
  crew : d.crew N r.X
  tepid : r.Tepid d.ℓ d.L (N * d.k)

lemma Tall.mono {r : Race I J K} {d : EvaluationScale ℕ} {N M}
    (h : r.Tall d N) (k : N ≤ M) : r.Tall d M :=
  ⟨h.cardI.trans k, h.cardJ.trans k, h.depth.trans k, h.crew.more k,
    h.tepid.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k) d.hk.le)⟩

end Race

/-- A counter consists of a pair of tests (through the cloud index). -/
structure Counter (I J K : Type) [Field K] where
  neg : ℕ → Regatta I K
  pos : ℕ → Regatta J K

/-- Bound output format by P, and propagate budgets with dilation M. -/
structure Counter.Fit [NumberField K] (t : Counter I J K)
    (r : Race I J K) (φ : Puiseux I K →+* Puiseux J K)
    (b : ℕ) (l : Level) (N M : ℕ) (P : ℝ) : Prop where
  neg_format : (t.neg b).Format l P
  pos_format : (t.pos b).Format l P
  neg {e : I → ℕ+} {S : I → ℝ} {s : Puiseux.GrowthBudget K e}
    (depth : ∀ i, 0 < S i)
    (pit : l.lam * s.pit S ≤ l.R * N)
    (c : r.CarriesSeed b s) :
    (t.neg b).Ready l P S (s.dilate M)
  pos {e : J → ℕ+} {S : J → ℝ} {s : Puiseux.GrowthBudget K e}
    (depth : ∀ j, 0 < S j)
    (pit : l.lam * s.pit S ≤ l.R * N)
    (c : r.Carries φ b s) :
    (t.pos b).Ready l P S (s.dilate M)

/-- A furnace with evaluation data. `p` and `q` specify the evaluations
in variables I and variables J respectively. -/
structure Stove (I J K : Type) [Field K] where
  C : PriceSystem ℕ
  p : ℕ → Port I K C.fire
  q : ℕ → Port J K C.fire
  ρ : ℝ → ℂ

namespace Stove
variable (s : Stove I J K)

/-- Successful gate and rounding conditions.
Metric admissibility of the furnace is separate. -/
structure Pressure (r : Race I J K) (φ : Puiseux I K →+* Puiseux J K) (d : EvaluationScale ℕ) (N : ℕ) :
    Prop where
  east : ∀ b, s.C.side b = .east
  complete : CompleteSpace s.C.fire.Top
  rounds : Rounds s.C.fire s.ρ
  align : ∀ᶠ b in s.C.U, (s.p b).Align (s.q b) φ
  rated : ∀ᶠ b in s.C.U, r.Rated b (s.p b) (s.q b) (s.C.t b) (N * d.R)

abbrev seed := pilot s.C.mood s.p
abbrev final := pilot s.C.mood s.q

abbrev negative (t : Counter I J K) (b : ℕ) : ℝ :=
  (t.neg b).reading s.ρ (s.p b) (s.C.price b)

abbrev positive (t : Counter I J K) (b : ℕ) : ℝ :=
  (t.pos b).reading s.ρ (s.q b) (s.C.price b)

end Stove

namespace Counter

variable (t : Counter I J K)

abbrev difference (s : Stove I J K) (b : ℕ) : ℝ :=
  s.positive t b - s.negative t b

/-- Two comparisons of readings, at this index and with error bound x in raw units. -/
structure Beats (s s' : Stove I J K) (b : ℕ) (x : ℝ) : Prop where
  neg : s'.negative t b ≤ s.negative t b + x
  pos : s.positive t b ≤ s'.positive t b + x

lemma Beats.le {t : Counter I J K} {s s' : Stove I J K} {b : ℕ} {x : ℝ}
    (h : t.Beats s s' b x) :
    t.difference s b ≤ t.difference s' b + 2 * x := by
  unfold difference
  linarith only [h.pos, h.neg]

lemma Beats.mono {t : Counter I J K} {s s' : Stove I J K} {b : ℕ} {x y : ℝ}
    (h : t.Beats s s' b x) (le : x ≤ y) : t.Beats s s' b y :=
  ⟨h.neg.trans (by gcongr), h.pos.trans (by gcongr)⟩

end Counter

end OAI.NumberTheory.Transcendence.VolumeComparison
