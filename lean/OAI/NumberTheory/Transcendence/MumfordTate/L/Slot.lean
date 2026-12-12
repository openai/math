module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Complexity
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Charts
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds
public import OAI.NumberTheory.Transcendence.Compiler.Actions

/-!
# Contract: a single compiled script slot (§L of paper 1)

One core supplies a script. After choosing numerical complexity bounds
and desired strength we get a tape running this script (its loops) and
guarantees for *all* covers internally satisfying certain chart conditions.
Each script+tape gate has one available top parameter, i.e. de Rham vector.

* `ordinary`: fixed-level families in label blocks. We can bridge between
  nearby labels staying in raw coordinates; ordinary smallness will also
  give archimedean height control.
* `whole`: for B, growing number of sheets, unbounded level etc.
  Terminal approximation concerns the gate in physical coordinates (not
  well conditioned relative to raw). Covers need not be full affine fibers.
* In both modes we can demonstrate good behavior up to state gauge in
  raw coordinates.

All logs natural. Constants are separated deliberately:

* `A`: geometry complexity as well as sheet-count (log/m), lift bound,
  inverse exponent on terminal sample drift;
* `factor A`: payoff for finite key palette, degree growth and state
  dimension charges;
* `R`: good precision requested when choosing the tape;
* `H`: jet cost (`jetCost R`), controls height and the eventual tape's
  overhead in terminal and bridge criterion;
* `K ρ`: requested terminal/bridge precision and charged rank fraction,
  after tape choice;
* `depthCost H K ρ`: log size of kernel alphabet; sensitivity in
  bridge criterion;
* `k`: starting width, fixed in *all* large-jet-length assertions;
* `N`: negligibility parameter, after all costs above fixed;
* `m`: jet length tending to infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Compiler MatrixApprox Matrix Filter
open Fintype (card)

variable {T F Sh : Type}

namespace Slot

def factor (A : ℕ) : ℕ := 2 ^ (A ^ 200)
abbrev Key (A : ℕ) := Fin (factor A)

/-- Log terminal alphabet-size bound. Also controls bridge sensitivity. -/
def depthCost (H K ρ : ℝ) := (reach H K ρ)^10

/-- Footprint cap for charges. -/
def vol (T F Sh : Type) [Fintype T] [Fintype F] [Fintype Sh] (A k : ℕ) : ℝ :=
  card Sh * ((factor A:ℝ) * k) ^ (card T + 2 * card F)

/-- Show matrix in ((jet × sheet) × station-pair) coordinates. -/
def display {k m s : ℕ} {R : Type} (D : ScriptMat T F Sh k m s R) :
    Matrix ((Fin m × Sh) × PM T F (width k s)) ((Fin m × Sh) × PM T F k) R :=
  D.submatrix
    (fun i => ((i.1.1, i.1.2, i.2.1), i.2.2))
    (fun i => ((i.1.1, i.1.2, i.2.1), i.2.2))

abbrev BlockKernel (T F : Type) (k s : ℕ) := Kernel T (PM T F (width k s)) (PM T F k)

variable [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  [Fintype Sh] [DecidableEq Sh]

section

variable {k m s : ℕ}
open PolyAction (Mon)

/-- For each sheet, some key works. For each key, all sheets marked
with it are good in that copy; the gauge and approximation witnesses
are for the entire copy. -/
def Ready {Ω : Type} (rank R : ℝ) (W : Sh → T → ℂ)
    (G : Ω → ScriptMat T F Sh k m s ℂ) : Prop :=
  ∃ key : Sh → Ω,
    ∀ ω, ∃ D : ScriptMat T F Sh k m s ℂ, ∃ L R',
      Near rank (-(R * m)) (warped L (G ω) R') D ∧
      MatSmall m D ∧
      ∀ i : Fin m × Sh, key i.2 = ω →
        Reads (display D) Mon.val Mon.val Mon.val Mon.val i (W i.2)

/-- Realize kernel expansion after a state gauge, up to error. -/
def Ends (rank K : ℝ) (J : BlockKernel T F k s)
    (W : Sh → T → ℂ) (G : ScriptMat T F Sh k m s ℂ) : Prop :=
  ∃ D : ScriptMat T F Sh k m s ℂ, ∃ L R',
    Expands (fun i => W i.2) J (display D) ∧
    Near rank (-(K * m)) G (warped L D R')

end

variable {C : Core T F} {n : ℕ} [NeZero n]

/-- Loop-invariant bounded top lifts on all sheets. -/
def Lifts (A : ℝ) (q : ℕ) (X : Charts C n Sh) (d : Sh → T → ℚ) : Prop :=
  (∀ p i, d (X.move p i) = d i) ∧
    ∀ i j, IsLift A q (QZ.ofZMod n (X.label i (.inr j))) (d i j)

lemma Lifts.mono {A A' : ℝ} {q : ℕ} {X : Charts C n Sh} {d : Sh → T → ℚ}
    (h : Lifts A q X d) (le : A ≤ A') : Lifts A' q X d :=
  ⟨h.1, fun i j => (h.2 i j).mono le⟩

def Cheap (A : ℕ) (H K ρ : ℝ) {k s : ℕ} (J : (ℕ → ℂ) → BlockKernel T F k s) : Prop :=
  ∀ a, ((J a).size:ℝ) ≤ Real.exp (depthCost H K ρ) ∧
    (J a).LowDeg (factor A * k)

/-- Archimedean sampling contract in both modes.
`physical` selects physical coordinates in the terminal clause. -/
structure Works (physical : Bool) (A : ℕ) (R K ρ : ℝ) (q k : ℕ)
    (sc : Script T F) (t : Tape qbar)
    (α : Key A → ℕ → ℂ) (N : ℝ) (m : ℕ)
    (J : (ℕ → ℂ) → BlockKernel T F k sc.len)
    (X : Charts C n Sh) : Prop where
  good {d} (hd : Lifts A q X d) {z : T → ℂ} (hz : ‖z‖ ≤ Real.exp (m / N)) :
    Ready (ρ * m * vol T F Sh A k) R (fun i => samplePt C.P (d i) z)
      (fun ω => X.raw q z sc (α ω) k t.here m)
  terminal (σ : qbar →+* ℂ)
      {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ Real.exp (m / N))
      {d} (hd : Lifts A q X d) {z : T → ℂ} (hz : ‖z‖ ≤ Real.exp (m / N))
      {W' : Sh → T → ℂ}
      (close : ∀ i, ‖samplePt C.P (d i) z - W' i‖ ≤ Real.exp (-(m : ℝ) / A))
      (fixed : ∀ p i, W' (X.move p i) = W' i) :
    Ends (ρ * m * vol T F Sh A k) K (J a) W'
      (if physical then X.physical q z sc a k (t.map σ) m
       else X.raw q z sc a k (t.map σ) m)

/-- Compatibility of labels and top de Rham coordinates for a bridge. -/
def Drift (C : Core T F) (q : ℕ) (δ : ℝ)
    (u u' : T → ZMod n) (z z' : T → ℂ) : Prop :=
  ∃ v : T → ℚ,
    QZ.mk ∘ v = (QZ.ofZMod n ∘ u') - (QZ.ofZMod n ∘ u) ∧ ‖v‖ ≤ δ ∧
    z' = (if q = 0 then z - C.P.val *ᵥ (fun j => (v j : ℂ)) else z)

abbrev Family (C : Core T F) (n : ℕ) [NeZero n] :=
  (T → ZMod n) → Charts C n (F → ZMod n)

def Numbered (X : Family C n) : Prop :=
  ∀ u s, (X u).label s = Sum.elim s u

def driftBound (H K ρ : ℝ) (q : ℕ) :=
  Real.exp (-(depthCost H K ρ)) / ((q : ℝ)+1)

/-- Additional guarantees for fixed levels. -/
structure Ordinary (A : ℕ) (H K ρ : ℝ) (q k : ℕ)
    (sc : Script T F) (t : Tape qbar)
    (N : ℝ) (m : ℕ) (X : Family C n) : Prop where
  small (σ : qbar →+* ℂ) (u)
      {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ Real.exp (m / N))
      {z : T → ℂ} (hz : ‖z‖ ≤ Real.exp (m / N)) :
    MatSmall (H * m) ((X u).raw q z sc a k (t.map σ) m)
  bridge (σ : qbar →+* ℂ) {u u'}
      {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ Real.exp (m / N))
      {z z' : T → ℂ} (hz : ‖z‖ ≤ Real.exp (m / N)) (hz' : ‖z'‖ ≤ Real.exp (m / N))
      (h : Drift C q (driftBound H K ρ q) u u' z z') :
    ∃ L R',
      Near (ρ * m * vol T F (F → ZMod n) A k) (-(K * m))
        ((X u).raw q z sc a k (t.map σ) m)
        (warped L ((X u').raw q z' sc a k (t.map σ) m) R')

/-- Guarantees for one request of precision and relative rank. -/
structure AtRate (C : Core T F) (A : ℕ) (R H K ρ : ℝ)
    (sc : Script T F) (t : Tape qbar) (q k : ℕ) : Prop where
  whole (d : ℕ) :
    ∀ᶠ (N : ℝ) in atTop, ∀ᶠ (m : ℕ) in atTop,
      ∃ α J, Cheap A H K ρ J ∧
        ∀ {n : ℕ} [NeZero n] {Sh : Type} [Fintype Sh] [DecidableEq Sh],
          (card Sh:ℝ) ≤ Real.exp ((A:ℝ) * m) →
          ∀ (X : Charts C n Sh), X.Valid → X.Tame d →
            Works true A R K ρ q k sc t α N m J X
  ordinary {n : ℕ} [NeZero n] (X : Family C n) :
    (∀ u, (X u).Valid) → Numbered X →
      ∀ᶠ (N : ℝ) in atTop, ∀ᶠ (m : ℕ) in atTop,
        (∃ α J, Cheap A H K ρ J ∧
          ∀ u, Works false A R K ρ q k sc t α N m J (X u)) ∧
        Ordinary A H K ρ q k sc t N m X

structure Runs (C : Core T F) (A : ℕ) (R H : ℝ)
    (sc : Script T F) (t : Tape qbar) : Prop extends t.Special C.a H where
  works (q k : ℕ) (hk : 0 < k) {K ρ : ℝ} : H^2 ≤ K → 0 < ρ → ρ ≤ 1 →
    AtRate C A R H K ρ sc t q k

end Slot

/-- Slot interface theorem. -/
class SlotTheorem : Prop where
  script {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F] [Nonempty T]
      (C : Core T F) :
    ∃ sc : Script T F, ∀ (A : ℕ), C.Complexity A →
      sc.len ≤ A^5 ∧
      ∀ R : ℝ, Slot.factor A ≤ R →
        ∃ t, Slot.Runs C A R (jetCost R) sc t

end OAI.NumberTheory.Transcendence.MumfordTate.L
