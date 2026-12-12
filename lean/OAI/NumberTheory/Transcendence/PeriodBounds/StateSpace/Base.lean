module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Word
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit

/-!
# AmbientSpace and pad

*Arithmetic estimates* §E.1. Definitions for statements.

AmbientSpace is a convenient complete space to house the inductive limit—it can be
larger. Ambient pad is `AmbientSpace.ambient`. The pad space `StateSpace` is even smaller:
closure of the exponentially localized states. Technical totalization: actually
we take the whole backdrop if this closure were empty, non-convex or non-W-closed.
Thus no axioms for nonemptiness, convexity or disk structure
are needed to use these types. The theorems for the model (separate) must include
that these fallbacks don't fire: equality to the ordinary closure.

* Finite ribbon states: `A (Labels B)`.
* `AmbientSpace.embed` embeds by product tails; these images model all finite ribbons.
* Measure accuracy of a finite representative by dist to `AmbientSpace.embed`.
* `x.val` : backdrop value of a pad state.
* `x.restrict B`, `x.rho n`: canonical restrictions (same, radial).
* `x.length` : subtracted length; used on localized points.
* `x.Close a S` : localization at scale S with constants a.
* `x.Localized` : exists a, x.Close a 1 (notational choice; scale absorbed).
* `x.Tails` : high or low tail bounds on canonical restrictions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]

/-! ## Finite bands -/

variable {A : Arena} {ι κ : Type}

def DigitBand.stitch (C : DigitBand (ι ⊕ κ))
    (x : A (Labels (C.pull Sum.inl))) (y : A (Labels (C.pull Sum.inr))) :
    A (Labels C) :=
  run C.divide.symm.toEquiv (x ⊠ y)

variable {B C L H : DigitBand ι}

def DigitBand.Parts.splice (p : B.Parts L H)
    (x : A (Labels L)) (y : A (Labels H)) : A (Labels B) :=
  run p.split.symm (x ⊠ y)

namespace DigitBand

/-- Restrict to C ≤ B by first grading off low digits (taking kernel)
then high digits (taking quotient). -/
def crop (h : C ≤ B) (x : A (Labels B)) : A (Labels C) :=
  Arena.gradeQ (finish h).split (Arena.gradeK (B.cut C.lo).split x)

variable [Finite ι]

/-- Embedding of finite spaces. -/
def grow (t : Therm) (h : C ≤ B) (x : A (Labels C)) : A (Labels B) :=
  (B.cut C.lo).splice (A.anchor _ t.l) ((finish h).splice x (A.anchor _ t.u))

def steps (B : DigitBand ι) (A : Arena) (t : Therm) (c : ι → ℤ) : A (Labels B) :=
  (B.cut c).splice (A.anchor _ t.l) (A.anchor _ t.u)

def step (B : DigitBand ι) (A : Arena) (t : Therm) (j : ℤ) : A (Labels B) :=
  B.steps A t (fun _ => j)

/-- Step-subtracted length on one band. -/
def len (B : DigitBand ι) (t : Therm) (x : A (Labels B)) : ℝ :=
  A.length x - A.length (B.step A t 0)

end DigitBand

inductive Tail where
  | low | high
  deriving DecidableEq

def Tail.cut (s : Tail) (j : ℤ) (i : ℕ) : ℤ :=
  match s with
  | .low => j - i
  | .high => j + i

namespace DigitBand

variable [Finite ι]

def Parts.SplitsLow (p : B.Parts L H) (t : Therm) (x : A (Labels B)) (δ : ℝ) : Prop :=
  ∃ y, dist x (p.splice (A.anchor _ t.l) y) ≤ δ

def Parts.SplitsHigh (p : B.Parts L H) (t : Therm) (x : A (Labels B)) (δ : ℝ) : Prop :=
  ∃ y, dist x (p.splice y (A.anchor _ t.u)) ≤ δ

def Parts.Splits (p : B.Parts L H) (t : Therm) : Tail → A (Labels B) → ℝ → Prop
  | .low => p.SplitsLow t
  | .high => p.SplitsHigh t

def Split (B : DigitBand ι) (t : Therm) (s : Tail) (j : ℤ) : A (Labels B) → ℝ → Prop :=
  (B.cut fun _ => j).Splits t s

def Tails (B : DigitBand ι) (t : Therm) (a : Bond) (s : Tail) (j : ℤ)
    (x : A (Labels B)) : Prop :=
  ∀ i, a.delay ≤ i → B.Split t s (s.cut j i) x (a.fee i)

end DigitBand

/-! ## AmbientSpace -/

abbrev box (ι : Type) (n : ℕ) := Labels (radial n : DigitBand ι)

def zeroSeries (A : Arena) (t : Therm) (ι : Type) [Finite ι] (n : ℕ) :
    A (box ι n) :=
  (radial n).step A t 0

abbrev rawBackdrop (A : Arena) (t : Therm) (ι : Type) [Finite ι] :=
  UL (Filter.hyperfilter ℕ) (zeroSeries A t ι)

def AmbientSpace (A : Arena) (t : Therm) (ι : Type) [Finite ι] : Type 1 :=
  rawBackdrop A t ι

namespace AmbientSpace

variable {t : Therm} [Finite ι] [Finite κ]

instance : MetricSpace (AmbientSpace A t ι) :=
  show MetricSpace (rawBackdrop A t ι) from inferInstance
instance : CompleteSpace (AmbientSpace A t ι) :=
  show CompleteSpace (rawBackdrop A t ι) from inferInstance
instance : Nonempty (AmbientSpace A t ι) :=
  show Nonempty (rawBackdrop A t ι) from inferInstance
instance : Space (AmbientSpace A t ι) :=
  show Space (rawBackdrop A t ι) from inferInstance
instance : WSpace (AmbientSpace A t ι) :=
  show WSpace (rawBackdrop A t ι) from inferInstance
instance : DiskSpace (AmbientSpace A t ι) :=
  show DiskSpace (rawBackdrop A t ι) from inferInstance

def raw (x : AmbientSpace A t ι) : rawBackdrop A t ι := x

def rep (x : AmbientSpace A t ι) : (n : ℕ) → A (box ι n) := UL.rep x.raw

def form (t : Therm) (x : ∀ n, A (box ι n)) : AmbientSpace A t ι := by
  classical
  exact if h : UL.Near (hyperfilter ℕ) x (zeroSeries A t ι) then h.pt else UL.base _ _

def embed (t : Therm) {B : DigitBand ι} (x : A (Labels B)) : AmbientSpace A t ι := by
  classical
  exact form t (fun n => if h : B ≤ radial n then DigitBand.grow t h x else zeroSeries A t ι n)

def stage (A : Arena) (t : Therm) (B : DigitBand ι) : Set (AmbientSpace A t ι) :=
  Set.range (embed (B := B) t)

def ambient (A : Arena) (t : Therm) (ι : Type) [Finite ι] : Set (AmbientSpace A t ι) :=
  closure (⋃ B, stage A t B)

def restrict (B : DigitBand ι) (x : AmbientSpace A t ι) : A (Labels B) := by
  classical
  exact limUnder (hyperfilter ℕ) (fun n =>
    if h : B ≤ radial n then DigitBand.crop h (x.rep n) else B.step A t 0)

def rho (n : ℕ) (x : AmbientSpace A t ι) : A (box ι n) := x.restrict (radial n)

def length (x : AmbientSpace A t ι) : ℝ :=
  limUnder atTop (fun n => (radial n).len t (x.rho n))

def steps (A : Arena) (t : Therm) (c : ι → ℤ) : AmbientSpace A t ι :=
  form t (fun n => (radial n).steps A t c)

def step (A : Arena) (t : Therm) (ι : Type) [Finite ι] (j : ℤ) : AmbientSpace A t ι :=
  steps A t (fun _ => j)

def tensor (x : AmbientSpace A t ι) (y : AmbientSpace A t κ) : AmbientSpace A t (ι ⊕ κ) :=
  form t (fun n => (radial n).stitch (x.rep n) (y.rep n))

def reindex (e : ι ≃ κ) (x : AmbientSpace A t ι) : AmbientSpace A t κ :=
  form t (fun n => run ((radial n).relabel e).toEquiv (x.rep n))

def Close (a : Bond) (S : ℝ) (x : AmbientSpace A t ι) : Prop :=
  ∀ n, a.Ready S n → ∃ y : A (box ι n),
    Arena.Caps t.l t.u y ∧ dist x (embed t y) ≤ a.fee n

def Localized (x : AmbientSpace A t ι) : Prop := ∃ a, x.Close a 1

def padSet (A : Arena) (t : Therm) (ι : Type) [Finite ι] : Set (AmbientSpace A t ι) :=
  closure {x | x.Localized}

end AmbientSpace

/-! ## StateSpace -/

structure StateHull {X : Type*} [MetricSpace X] [Space X] [WSpace X] (s : Set X) : Prop where
  closed : IsClosed s
  geoconvex : Geoconvex s
  wClosed : WClosed s
  nonempty : s.Nonempty

open Classical in
def StateSpace.carrier (A : Arena) (t : Therm) (ι : Type) [Finite ι] : Set (AmbientSpace A t ι) :=
  if StateHull (AmbientSpace.padSet A t ι) then AmbientSpace.padSet A t ι else Set.univ

variable {t : Therm} [Finite ι] [Finite κ]

theorem StateSpace.body : StateHull (carrier A t ι) := by
  unfold carrier
  split
  · assumption
  · exact ⟨isClosed_univ, Geoconvex.univ, fun _ _ => trivial, Set.univ_nonempty⟩

def StateSpace (A : Arena) (t : Therm) (ι : Type) [Finite ι] : Type 1 :=
  StateSpace.carrier A t ι

namespace StateSpace

def val (x : StateSpace A t ι) : AmbientSpace A t ι := (x : carrier A t ι).1

def mk (x : AmbientSpace A t ι) (h : x ∈ carrier A t ι) : StateSpace A t ι := ⟨x, h⟩

theorem mem (x : StateSpace A t ι) : x.val ∈ carrier A t ι := (x : carrier A t ι).property

@[simp] theorem val_mk (x : AmbientSpace A t ι) (h) : (mk x h).val = x := rfl

instance : MetricSpace (StateSpace A t ι) :=
  show MetricSpace (carrier A t ι) from inferInstance

instance : CompleteSpace (StateSpace A t ι) := body.closed.completeSpace_coe

instance : Nonempty (StateSpace A t ι) := body.nonempty.coe_sort

instance : Space (StateSpace A t ι) := body.geoconvex.space

instance : WSpace (StateSpace A t ι) := body.wClosed.space

instance : DiskSpace (StateSpace A t ι) := body.wClosed.disk

theorem isometry_val : Isometry (val : StateSpace A t ι → _) := isometry_subtype_coe

@[ext] theorem ext {x y : StateSpace A t ι} (h : x.val = y.val) : x = y :=
  isometry_val.injective h

theorem wMap_val : WMap (val : StateSpace A t ι → _) := body.wClosed.wMap_val

theorem padSet_subset : AmbientSpace.padSet A t ι ⊆ carrier A t ι := by
  unfold carrier; split <;> simp

open Classical in
def ofVal (x : AmbientSpace A t ι) : StateSpace A t ι :=
  if h : x ∈ carrier A t ι then mk x h else Classical.ofNonempty

theorem val_ofVal {x : AmbientSpace A t ι} (h : x ∈ carrier A t ι) :
    (ofVal x).val = x := by rw [ofVal, dite_eq_left h]; rfl

def restrict (B : DigitBand ι) (x : StateSpace A t ι) : A (Labels B) := x.val.restrict B

def rho (n : ℕ) (x : StateSpace A t ι) : A (box ι n) := x.restrict (radial n)

def tensor (x : StateSpace A t ι) (y : StateSpace A t κ) : StateSpace A t (ι ⊕ κ) :=
  ofVal (x.val.tensor y.val)

def reindex (e : ι ≃ κ) (x : StateSpace A t ι) : StateSpace A t κ :=
  ofVal (x.val.reindex e)

def length (x : StateSpace A t ι) : ℝ := x.val.length

def Close (a : Bond) (S : ℝ) (x : StateSpace A t ι) : Prop := x.val.Close a S

def Localized (x : StateSpace A t ι) : Prop := ∃ a, x.Close a 1

def Tails (a : Bond) (s : Tail) (j : ℤ) (x : StateSpace A t ι) : Prop :=
  ∀ B : DigitBand ι, B.Tails t a s j (x.restrict B)

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
