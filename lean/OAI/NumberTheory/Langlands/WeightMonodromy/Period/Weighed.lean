module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Transfers
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Endgame
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.DyeMatrix
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Crop

@[expose] public section

noncomputable section

/-!
# Calibration invariants

Single-stage predicates.

* `Calm`: energy budget and a few lower pairing bounds to maintain
  throughout, against signed destination (negative), tags (negative),
  masks (±), dummy (+), and in power case also destination-side spare (+).
* `Cue`: nonnegative against one positive tag-and-destination column.
* `Heard`: nonnegative against such a graph, i.e. full tag family.
* `Choir`: a priced family of mask tests.
* `Won`: an output block recovered (up to one leakage cost).
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio

open PageMatrix

variable {r : Run} {M : ℕ → Type} (s : Studio r M)

local notation "ι" => inc (R := s.R)

/-- Bounds entirely on mask and tag areas. -/
structure Quiet (θ : r.Ship) (x : s.S) : Prop where
  tag : 0 ≤ pairing x ((s.book θ).neg (zone r.C.tag))
  mask_pos (b n) : 0 ≤ pairing x ((s.book θ).pos (zone (r.C.veil b n)))
  mask_neg (b n) : 0 ≤ pairing x ((s.book θ).neg (zone (r.C.veil b n)))
  dummy {b} {v : r.C.Ax → r.Tincture M b} (h : Run.Solo v) (n) (g : r.Mime M) :
    0 ≤ pairing x ((s.book θ).cpos
      (ι (r.C.veil b n) * s.post.motif v - ι r.C.tag * s.post.noteCol g))

structure CalmAt (θ : r.Ship) (x : s.S) : Prop where
  charged : r.c.Charged (s.book θ) x
  quiet : s.Quiet θ x
  spare (hr : r.c.rank = false) :
    0 ≤ pairing x ((s.book θ).pos (box r.C.dst (box (r.C.out true) 1)))

def Calm (w : Window) (x : s.S) : Prop :=
  ∀ θ, r.Docked w θ → s.CalmAt θ x

/-- Bound vs a single tag-and-destination column, with tag part split. -/
structure Cue (θ : r.Ship) (x : s.S)
    (v : Matrix r.C.Tags Unit s.R) (c : Matrix r.C.Out Unit s.R) : Prop where
  split : CSplit v
  bound : 0 ≤ pairing x ((s.book θ).cpos (ι r.C.tag * v + ι r.C.dst * c))

/-- Bound vs a whole tag-and-destination graph. -/
def Heard (θ : r.Ship) (x : s.S) (C : Matrix r.C.Out r.C.Tags s.R) : Prop :=
  0 ≤ pairing x ((s.book θ).cpos (graph r.C.tag r.C.dst C))

/-- Mask profiles (with at least one unit coordinate) and layouts,
forming a jointly priced family across the layouts. -/
structure Choir (w : Window) {b : Bool}
    (θ : r.C.Ax → r.Ship) (v : r.C.Ax → r.C.Ax → r.Tincture M b) : Prop where
  dock (i) : r.Docked w (θ i)
  solo (i) : Run.Solo (v i)
  cost (n z) :
    2 * ∑ i, pairing z ((s.book (θ i)).cpos (ι (r.C.veil b n) * s.post.motif (v i))) ≤
      dist z 0 ^ 2 + Fintype.card r.C.Ax

abbrev Won (θ : r.Ship) (x : s.S) (e : Matrix r.C.Out r.C.Out s.R) : Prop :=
  r.c.Won (s.book θ) x e

/-! ### Initial (before switching and trimming) -/

/-- Before switching, the negative bound is against both source and
destination together; spare is in source, not destination. -/
structure Fresh (θ : r.Ship) (x : s.S) : Prop where
  energy : dist x 0 ^ 2 ≤ r.c.budget
  neg : r.c.budget ≤ pairing x ((s.book θ).neg (zone r.C.src + zone r.C.dst))
  dst : 0 ≤ pairing x ((s.book θ).pos (zone r.C.dst))
  quiet : s.Quiet θ x
  spare (hr : r.c.rank = false) :
    0 ≤ pairing x ((s.book θ).pos (box r.C.src (box (r.C.out true) 1)))

/-- A starting positive bound in the source area. -/
def Begins (θ : r.Ship) (x : s.S) (F : r.Play M) : Prop :=
  0 ≤ pairing x ((s.book θ).cpos (s.post.col _ F.prelude))

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Studio

/-!
# Arithmetic interface and calibration goal

A frame chooses a marker-wise Galois base label for each request.
Boarding with a shift and sail (translate) identifies a layout.
In that layout we use the base label translated by the sail.

An initial state tests well against all the raw high probes
(indexed also by tag and tag keys). We also ask for protection
through static changes of window, and an information budget on
families of mask probes in label-adapted layouts. This, and some
basic soundness conditions, constitute the `Weighed` property.

`Calibration` is the elimination of both wagers using these
and the moving-window transfer experiments.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Run

variable (r : Run) (M : ℕ → Type)

abbrev Frame := r.Mast → r.Face M

def breeze (h : r.Sail) : r.Face M := fun i _ => r.P.loc.galMap (h i)

def seek (b : Bool) (i : r.C.Ax) : r.Mast :=
  fun _ => (r.P.sheet b).basis i

def port (g : r.Mast) (k : r.C.Tags) (h : r.Sail) : r.Ship :=
  r.board g (fun i => r.shift i k) h

theorem docked_port (g k h) : r.Docked .second (r.port g k h) :=
  ⟨fun _ => (r.c.shift_lt _ _).le, fun _ e => by cases e⟩

variable {r M} in
def call (f : r.Frame M) (b : Bool) (i : r.C.Ax) : r.C.Ax → r.Tincture M b :=
  r.pose b (f (r.seek b i))

end Run

variable {r : Run} {M : ℕ → Type}

structure Studio.Awake (s : Studio r M) (f : r.Frame M) (x : s.S) : Prop where
  fresh (θ) : r.Docked .first θ → s.Fresh θ x
  begins (g h k keys piv) :
    s.Begins (r.port g k h) x ⟨r.breeze M h * f g, k, keys, piv⟩

structure Triptych.Weighed (T : Triptych r M) (f : r.Frame M) : Prop where
  regular (w) : (T.stage w).Regular
  truth (w b) : r.TrueDye w ((T.stage w).ink.dye b)
  awake : ∃ x, T.first.Awake f x
  choir (w θ) (h : ∀ i, r.Docked w (θ i)) (b) :
    (T.stage w).Choir w θ (Run.call f b)
  calm (p : Phase) {x} : (T.stage p.broad).Calm p.broad x →
    (T.stage p.narrow).Calm p.narrow (T.fall p x)
  prize {θ} (dock : r.Docked .third θ) {x} :
    T.second.Won θ x T.second.post.prize →
    T.third.Won θ (T.fall .finish x) T.third.post.prize

/-- Calibration goal, the purely local three-window engine. -/
def Calibration : Prop :=
  ∀ (r : Run) {M : ℕ → Type} {T : Triptych r M} {f : r.Frame M} {P : Pens r},
    r.c.Loud → T.Weighed f → T.Transfers P → P.Valid → r.Success

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
