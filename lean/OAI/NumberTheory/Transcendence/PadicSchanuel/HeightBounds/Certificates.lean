module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ArchimedeanPhases

/-!
# Height certificates

Bound the local and adelic heights of operators on truncated Laurent series, uniformly
in the truncation threshold. The bounds are used on both sides of the comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
open OAI.NumberTheory.Transcendence.Schanuel Places Calibration

structure HeightBudget where
  k : ℝ
  k_pos : 0 < k
  a : ℝ
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  good : Shot → Prop
  env : Place → ℝ → ℝ → Prop
  sound {v r b} : env v r b → 0 ≤ r ∧ r ≤ b ∧ v.a ≤ r
  shot {S} : good S → env S.place (S.v.a * cap k a) (cap k a)

def gamma (k a : ℝ) (arc : Bool) : ℝ :=
  k ^ (if arc then -a/1000 else -1+60*a)

section
variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N : ℕ}

def heightBudget (M : Marks A i N) (arc : Bool) (s : ℝ) : HeightBudget where
  k := C.k i
  k_pos := C.k_pos _
  a := C.a
  rate := gamma (C.k i) C.a arc
  rate_nonneg := Real.rpow_nonneg (C.k_pos _).le _
  good S := M.Good arc S s
  env := Envelope A i N
  sound h := ⟨h.nonneg, h.le, h.a⟩
  shot h := h.envelope
end

def affineBudget (r b P Q : ℝ) : ℝ :=
  r * P + (b - r) * Q

def HeightBudget.localBound (m : HeightBudget) (S : Shot) (P Q wt : ℝ) : ℝ :=
  affineBudget (S.v.a * cap m.k m.a) (cap m.k m.a) P Q - wt / (2 * S.h m.k m.a)

def HeightBudget.globalBound (m : HeightBudget) (r b P Q wt : ℝ) : ℝ :=
  affineBudget r b P Q + r * m.rate * wt

variable (m : HeightBudget)
variable {X : Type} [Fintype X] [DecidableEq X]

abbrev ComplexMatrix (X : Type) := Matrix X X ℂ
abbrev LaurentMatrix (X : Type) := Matrix X X (Laurent MetricComparison.Key)

/-- The local height bounds at each sampled specialization. -/
def HasLocalBound (f : Shot → ComplexMatrix X) (P Q wt : ℝ) : Prop :=
  ∀ S, m.good S → MatrixHeight.LocalBound S.v (m.localBound S P Q wt) (f S)

/-- The Laurent matrix satisfies the global height bounds. -/
def HasGlobalBound (p : LaurentMatrix X) (P Q wt : ℝ) : Prop :=
  ∀ v r b, m.env v r b → Laurent.Pays v (m.globalBound r b P Q wt) p

/-- The Laurent matrix evaluates to the prescribed specialized matrix. -/
def EvaluatesTo (p : LaurentMatrix X) (f : Shot → ComplexMatrix X) : Prop :=
  ∀ S, m.good S → ∀ z : MetricComparison.Key → ℂˣ,
    (z .u : ℂ) = S.u → (z .t : ℂ) = S.y →
    Laurent.run S.σ z p = f S

/-- Cost of an atom of a given weight:

* if below the cut, an actual exact Laurent recipe with local
  bills as given
* if above, no recipe needed (but still good bounds on the response)

We also allow the function of shots to be changed away from the
good shots (below, via a congruence lemma).
-/
structure BoundedTerm (cut : ℝ) (f : Shot → ComplexMatrix X) (wt P Q : ℝ) : Prop where
  reaches : HasLocalBound m f P Q wt
  exact_match : wt < cut → ∃ p, EvaluatesTo m p f ∧ HasGlobalBound m p P Q wt

/-- Construct a bound at a fixed cutoff from weighted terms. -/
inductive BoundAtCutoff (cut : ℝ) : (Shot → ComplexMatrix X) → ℝ → ℝ → ℝ → Prop where
| single {f wt P Q} (hw : 0 ≤ wt) (h : BoundedTerm m cut f wt P Q) : BoundAtCutoff cut f wt P Q
| add {f g d P Q} (h : BoundAtCutoff cut f d P Q) (k : BoundAtCutoff cut g d P Q) :
    BoundAtCutoff cut (fun S => f S + g S) d (P+1) Q

| mono {f d P Q d' P' Q'} (h : BoundAtCutoff cut f d P Q) (hd : d' ≤ d)
    (hP : P ≤ P') (hQ : Q ≤ Q') : BoundAtCutoff cut f d' P' Q'
| congr {f g d P Q} (h : BoundAtCutoff cut f d P Q) (e : ∀ S, m.good S → f S = g S) :
    BoundAtCutoff cut g d P Q

/-- An all-cut budget guarantee for an operator on the shot variables;
d is a lower bound on atom weights. -/
def UniformBound (f : Shot → ComplexMatrix X) (d P Q : ℝ) : Prop :=
  ∀ cut, BoundAtCutoff m cut f d P Q

/-- A scalar gives a uniformly bounded multiple of the identity matrix. -/
def ScalarBound (f : Shot → ℂ) (d P Q : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y],
    UniformBound m (fun S => f S • (1 : ComplexMatrix Y)) d P Q

/-- At a given cutoff, bound the specialized values, Laurent matrix, and error. -/
structure TruncationBound (cut : ℝ) (p : LaurentMatrix X) (f : Shot → ComplexMatrix X) (P Q : ℝ) : Prop where
  shot : HasLocalBound m f P Q 0
  global : HasGlobalBound m p P Q cut
  error : ∀ S, m.good S → ∀ z : MetricComparison.Key → ℂˣ,
    (z .u : ℂ) = S.u → (z .t : ℂ) = S.y →
    MatrixHeight.LocalBound S.v (m.localBound S P Q cut) (Laurent.run S.σ z p - f S)

end OAI.NumberTheory.Transcendence.PadicSchanuel.HeightBounds
