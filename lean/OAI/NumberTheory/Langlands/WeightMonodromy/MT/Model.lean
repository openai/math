module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.GradeDefs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# A semantic model for readings

Paper 7, tests-measurements (MT). We organize the logic of simultaneous
readings (including approximate readings and the rear convention) via
models on the fixed type of variables of `MT.Values`. A context of
required readings can then be represented simply by any property on
models equivalent to that conjunction; supply is logical implication.

Models carry a displacement profile, with readings meaning zeros;
the profile must belong to the closure of all finite-register profiles.
This gives access to the finite reading calculus. Rear and candidate
conditions are imposed on paid variables; witnesses for logical use
are available by a saturation condition. The construction of models
will use compactness and `MT5`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square

variable {G : Geo finiteKit} {A : AL} {B : Bank}

/-- Probe and value, for evaluating displacement. -/
structure Test (G : Geo finiteKit) where
  A : AL
  r : Em G A
  f : Ω → A

def test (r : Em G A) (f : Ω → A) : Test G := ⟨A,r,f⟩

/-- A register with the variables assigned, and a state at least
at some floor (possibly negative). -/
structure Scene (G : Geo finiteKit) where
  A : AL
  x : State G A.lab
  draw : A → Ω
  low : ∃ t, LowAll x t

def Scene.error (s : Scene G) (r : Test G) : ℝ :=
  miss r.r s.x (r.f ∘ s.draw)

def Scene.Has (s : Scene G) (r : Test G) : Prop :=
  Sees r.r s.x (r.f ∘ s.draw)

lemma Scene.error_nonneg (s : Scene G) (r : Test G) : 0 ≤ s.error r :=
  miss_nonneg _ _ _

lemma Scene.has_iff {s : Scene G} {r : Test G} :
    s.Has r ↔ s.error r = 0 := sees_iff

/-- A displacement profile. -/
abbrev Record (G : Geo finiteKit) := Test G → ENNReal

def Scene.eval (s : Scene G) : Record G :=
  fun r => ENNReal.ofReal (s.error r)

lemma Scene.eval_eq_zero {s : Scene G} {r : Test G} :
    s.eval r = 0 ↔ s.Has r := by
  rw [Scene.eval, ENNReal.ofReal_eq_zero, Scene.has_iff, le_antisymm_iff]
  simp only [Scene.error_nonneg, and_true]

def Sound (d : Record G) : Prop :=
  d ∈ closure (Set.range Scene.eval)

def Saturated (d : Record G) : Prop :=
  ∀ (A C : AL) (f : Ω → A), Cyl f →
    ∀ S : Set (Em G (A.prod C)), S.Nonempty → DirectedOn (· ≤ ·) S →
      (∀ r ∈ S, ∃ q : Em G A,
        (grade (A := A.lab) (B := C.lab) r.state).1 = q.state ∧ d (test q f) = 0) →
      ∃ g : Ω → C, Cyl g ∧ ∀ r ∈ S, d (test r fun ω => (f ω, g ω)) = 0

/-- A fallback so we can read every paid variable as a valid rear specification. -/
def trim (s : Cut) : Cut := by
  classical exact if MeasurableSet s then s else ∅

lemma measurable_trim (s : Cut) : MeasurableSet (trim s) := by
  unfold trim
  split_ifs with hs
  exact hs
  exact .empty

lemma trim_eq {s : Cut} (hs : MeasurableSet s) : trim s = s := by
  unfold trim; exact ite_eq_left hs

/-- Rear demands of one variable to height h. -/
def Paid.rear (B : Bank) (h : ℝ) {A : AL} : Paid A → List (Test B.geo)
  | .leaf i s A =>
      [test (B.screen A (trim s)ᶜ h) (Paid.leaf i s A).eval]
  | .frag s A ps port ne =>
      let g := (Paid.frag s A ps port ne).eval
      [test (B.screen A (trim s)ᶜ h) g,
       test (B.screen A (trim s) h)
         (fun ω => port (fun i => (ps i).eval ω) - g ω)]

structure Model (B : Bank) where
  d : Record B.geo
  sound : Sound d
  sat : Saturated d
  low (A : AL) (f : Ω → A) : Uses Set.univ f → d (test (Em.c B.geo A 0) f) = 0
  rear (A : AL) (x : Paid A) {h : ℝ} : 0 ≤ h → ∀ r ∈ x.rear B h, d r = 0

namespace Model

/-- The model has this reading. -/
def Read (m : Model B) (r : Em B.geo A) (f : Ω → A) : Prop :=
  Cyl f ∧ m.d (test r f) = 0

lemma Read.cyl {m : Model B} {r : Em B.geo A} {f : Ω → A}
    (h : m.Read r f) : Cyl f := h.1

def Has (m : Model B) (t : Test B.geo) : Prop :=
  m.Read t.r t.f

lemma has_iff {m : Model B} {t : Test B.geo} :
    m.Has t ↔ Cyl t.f ∧ m.d t = 0 := Iff.rfl

variable {X Y : Type*}

/-- Full reading at a temperature profile (typically used when convex,
a true tap). We quantify over finite-valued postprocessings to allow X
to be infinite; f still has finite range since it's a cylinder. -/
structure Tap (m : Model B) (p : Profile) (f : Ω → X) : Prop where
  cyl : Cyl f
  read (A : AL) (e : X → A) : m.Read (B.shade A p) (fun ω => e (f ω))

/-- Type on s: full transparency off s and readability at floor zero.
Typically used for cellwise convex s. -/
def TypeOn (m : Model B) (s : Cut) (f : Ω → X) : Prop :=
  ∀ h, 0 ≤ h → m.Tap (patch sᶜ h) f

/-- The finite-group value clears s: every screen there reads it
(but is not asked to read nonlinear functions of it). -/
def Clear (m : Model B) (s : Cut) {α : Type} [AddCommGroup α] [Finite α]
    (f : Ω → α) : Prop :=
  ∀ h, 0 ≤ h → m.Read (B.screen (labOf α) s h) f

/-- Hot: has every scalar reading. -/
def Hot (m : Model B) (f : Ω → X) : Prop :=
  ∀ h : ℝ, m.Tap (fun _ => h) f

variable {m : Model B} {p : Profile} {f : Ω → X} {s : Cut}

lemma Tap.map (h : m.Tap p f) (e : X → Y) : m.Tap p (fun ω => e (f ω)) :=
  ⟨h.cyl.map e,fun A t => h.read A (t ∘ e)⟩

lemma TypeOn.cyl (h : m.TypeOn s f) : Cyl f :=
  (h 0 le_rfl).cyl

lemma TypeOn.map (h : m.TypeOn s f) (e : X → Y) :
    m.TypeOn s (fun ω => e (f ω)) :=
  fun a ha => (h a ha).map e

lemma Hot.cyl (h : m.Hot f) : Cyl f := (h 0).cyl

lemma Hot.map (h : m.Hot f) (e : X → Y) :
    m.Hot (fun ω => e (f ω)) :=
  fun a => (h a).map e

lemma Clear.cyl {α : Type} [AddCommGroup α] [Finite α] {f : Ω → α}
    (h : m.Clear s f) : Cyl f := (h 0 le_rfl).cyl

lemma clear_leaf (m : Model B) (i : ℕ) {s : Cut} (hs : MeasurableSet s)
    (α : Type) [AddCommGroup α] [Finite α] :
    m.Clear sᶜ (leaf i s α) := by
  intro h hh
  refine ⟨(uses_leaf (Set.mem_univ i)).cyl,
    m.rear _ (Paid.leaf i s (labOf α)) hh _ ?_⟩
  rw [Paid.rear, trim_eq hs]
  exact List.mem_cons_self

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
