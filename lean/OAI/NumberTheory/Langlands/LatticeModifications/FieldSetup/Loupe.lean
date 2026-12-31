module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Raster
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Quake

/-!
# Point boxes in a chosen reading

Coordinates are indexed by `S.clock.Osc`. The selector `read` chooses one
of the two orders for reading each panel. Main cases:
* native: read in just one order;
* common (P4 §42): at a wall swapping two legs, read each exchanging leg
  on the side where it comes first.

`Loupe.shell` defines the box by coordinate tests on lattices through
the required depths (an intrinsic characterization, not imposing
particular lifts). The pivot frames are fixed once at the center.
Membership ignores the label; it is defined on all compatible pairs of
strings. This is important, for example, when changing label by small
real offsets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F}

abbrev Reading (S : FieldSetup F) := S.clock.Panel → Bool

namespace QuakeShape

variable (a : S.QuakeShape) (r : S.Reading)

/-- Profile index of each panel on its reading side. -/
abbrev spot (i : S.clock.Panel) := (a.arr (r i)).panelEquiv.symm i

abbrev mark (i : S.clock.Panel) := (a.profile (r i)).step (a.spot r i)

abbrev InkFrame (i : S.clock.Panel) (R : Type) [CommRing R] :=
  Gauge ((a.profile (r i)).size (a.spot r i))
    ((a.profile (r i)).Factors (a.spot r i)) R

/-- Arbitrary, fixed through changes in tags. -/
def markCoord (i : S.clock.Panel) :
    Fin (S.clock.dim i) ≃ (a.mark r i).UpperIdx :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Step.card_upperIdx]
    simpa [spot] using! ((a.arr (r i)).panelDim_eq (a.spot r i)).symm)

def prevails (i j : S.Leg) : Prop := ClockData.Earlier (a.order (r (.inl j))) i j

/-- Strict coordinate cone (of directions). -/
abbrev cone (p : ℝ) := S.clock.dropCone p (a.prevails r)

/-- Strict depths with margin `g`. -/
abbrev Clear (p g : ℝ) (z) := S.clock.Drop p (a.prevails r) g z

lemma cone_native (s : Bool) (p : ℝ) :
    a.cone (fun _ ↦ s) p = S.clock.dropCone p (ClockData.Earlier (a.order s)) :=
  rfl

end QuakeShape

namespace Scope.Quake

variable {p : Nat.Primes} {l : S.Scope p}

abbrev FrameRing (p : Nat.Primes) := Witt.Frame p (Tilt p (Cp p))
abbrev Ainf (p : Nat.Primes) := WittVector p (unitBall (Tilt p (Cp p)))

variable (q : l.Quake) (r : S.Reading)
abbrev readTag (i : S.clock.Panel) := (q.tags (r i)).z (q.shape.spot r i)


section
variable {q}

abbrev Pair.prev (x : q.Pair) (i : S.clock.Panel) :=
  (x.string (r i)).prev (q.shape.spot r i)

abbrev Pair.post (x : q.Pair) (i : S.clock.Panel) :=
  (x.string (r i)).post (q.shape.spot r i)

lemma Pair.modifies (x : q.Pair) (i : S.clock.Panel) :
    (q.shape.mark r i).Modifies (q.readTag r i) (x.prev r i) (x.post r i) :=
  (x.string _).modifies _

end

/-- A center for rectangular boxes. -/
structure Loupe where
  center : q.Pair
  frame : ∀ i : S.clock.Panel, q.shape.InkFrame r i (FrameRing p)
  pre (i) : Coset.mk (Ainf p) (frame i) = center.prev r i
  post (i) : Coset.mk (Ainf p) (frame i * (q.shape.mark r i).diag (q.readTag r i)) =
    center.post r i

variable {q}

/-- Choose a pivot arbitrarily. -/
def Pair.loupe (x : q.Pair) : q.Loupe r where
  center := x
  frame i := (x.modifies r i).choose
  pre i := (x.modifies r i).choose_spec.1
  post i := (x.modifies r i).choose_spec.2

@[simp] lemma Pair.loupe_center (x : q.Pair) : (x.loupe r).center = x := rfl

variable {r}

namespace Loupe

variable (X : q.Loupe r)

/-- Reading zero on one axis. -/
def Hits (y : q.Pair) (i : S.clock.Osc) (d : ℝ) : Prop :=
  (q.shape.mark r i.1).Raster (q.readTag r i.1) (X.frame i.1)
    (Tags.depth p (Tilt p (Cp p)) d)
    (y.prev r i.1) (y.post r i.1) (q.shape.markCoord r i.1 i.2)

lemma hits_center (i d) : X.Hits X.center i d := by
  refine ⟨0,rfl, Step.plates_zero.mpr ?_⟩
  rw [X.pre, X.post]
  exact ⟨.refl .., .refl ..⟩

lemma Hits.mono {X : q.Loupe r} {y i d d'} (h : X.Hits y i d) (hle : d' ≤ d) :
    X.Hits y i d' :=
  Step.Raster.mono h <| Witt.Frame.ideal_anti <|
    div_le_div_of_nonneg_right hle
      (Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)).le

/-- Box. If there are no legs also hold the static vertex fixed. -/
def shell (z : S.clock.Osc → ℝ) : Set q.Pair :=
  {y | (IsEmpty S.Leg → ∀ s, (X.center.string s).lat 0 = (y.string s).lat 0) ∧
    ∀ i, X.Hits y i (z i)}

lemma center_mem (z) : X.center ∈ X.shell z :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ X.hits_center ..⟩

lemma antitone_shell : Antitone X.shell := by
  intro z z' hz y hy
  exact ⟨hy.1, fun i ↦ (hy.2 i).mono (hz i)⟩

lemma same_mem {y y' : q.Pair} (h : y.string = y'.string) (z) :
    y ∈ X.shell z ↔ y' ∈ X.shell z := by cases y; cases y'; cases h; rfl

end Loupe

