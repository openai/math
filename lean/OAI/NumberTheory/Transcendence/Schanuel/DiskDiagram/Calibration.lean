module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice

/-!
# Calibrated diagrams

The relation on families of configurations respects products, shifts,
reference maps and lattice operations. At the centers of the disks, related
configurations also have equal length. Boundary families are indexed by
samples on the circles.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Filter Topology
open StateSpace Circuit CAT Growth

/-- Index data common to the slots, with reference coordinate `k`.
The instruction labels and maps may depend on `k` but not otherwise
on the index or slot. -/
structure DiagramScale (ι J : Type) extends Scale ι where
  k : ι → ℕ
  arena : J → ι → StateSpace

variable {ι J : Type}

/-- Use the mesoscopic calculus in a slot. -/
abbrev DiagramScale.batch (R : DiagramScale ι J) (j : J) : ScaledFamily ι :=
  ⟨R.toScale, R.arena j⟩

/-- Reference labels with macroscopic size bound. -/
structure Wire (R : DiagramScale ι J) where
  carrier : ℕ → Type
  [group : ∀ k, AddCommGroup (carrier k)]
  [alphabet : ∀ k, Alphabet (carrier k)]
  narrow : ∃ C : ℝ, ∀ᶠ i in R.U, R.weight i * width (carrier (R.k i)) ≤ C

attribute [instance] Wire.group Wire.alphabet

namespace Wire

variable {R : DiagramScale ι J}

instance : CoeFun (Wire R) (fun _ => ℕ → Type) := ⟨carrier⟩

abbrev prod (X Y : Wire R) : Wire R where
  carrier k := X k × Y k
  narrow := by
    obtain ⟨C, hC⟩ := X.narrow
    obtain ⟨D, hD⟩ := Y.narrow
    use C + D
    filter_upwards [hC, hD] with i h g
    rw [width_prod, mul_add]
    exact add_le_add h g

/-- Actual labels pulled back along the reference-coordinate map. -/
abbrev lab (X : Wire R) (i : ι) : Type := X (R.k i)

/-- Families over an auxiliary sampling type, over (`slot`) the slots. -/
abbrev States [StateSpace.Facts] (X : Wire R) {P : Type} (slot : P → J) :=
  ∀ p : P, LimitState (R.batch (slot p)) X.lab

/-- Families of raw states. -/
abbrev Family (X : Wire R) (A : Type) :=
  ∀ (j : J) (i : ι), A → R.arena j i (X.lab i)

end Wire

section

variable [StateSpace.Facts]

/-- A reference-diagram predicate with its closure properties. -/
structure PP (R : DiagramScale ι J) (P : Type) (slot : P → J) where
  /-- The related families. -/
  Related (X : Wire R) : X.States slot → Prop
  anchor (X : Wire R) (s : ℝ) : Related X (fun _ => LimitState.anchor _ _ s)
  shift {X} {x} : Related X x → (s : ℝ) → Related X (fun p => LimitState.shift (x p) s)
  pack {X Y} {x y} (hx : Related X x) (hy : Related Y y) :
    Related (X.prod Y) (fun p => LimitState.pack (x p) (y p))
  gradeQuotient {X} {x} (hx : Related X x) (Q K : Wire R) (e : ∀ k, X k ≃+ Q k × K k) :
    Related Q (fun p => LimitState.gradeQuotient (fun i => (e (R.k i)).toEquiv) (x p))
  gradeKernel {X} {x} (hx : Related X x) (Q K : Wire R) (e : ∀ k, X k ≃+ Q k × K k) :
    Related K (fun p => LimitState.gradeKernel (fun i => (e (R.k i)).toEquiv) (x p))

/-- A diagram predicate at centers, where length comparisons hold. -/
structure Center (R : DiagramScale ι J) extends PP R J id where
  length_eq {X} {x} : Related X x → ∀ j j', (x j).length = (x j').length

/-! ### Lattice operations -/

variable {R : DiagramScale ι J} {X : Wire R}

namespace PP

private def diff (X : Type) [AddCommGroup X] : X × X ≃+ X × X where
  toEquiv := diffChart X
  map_add' := by intro _ _; ext <;> simp [add_sub_add_comm]

variable {P : Type} {slot : P → J}
variable (g : PP R P slot) {x y : X.States slot}

lemma inf (hx : g.Related X x) (hy : g.Related X y) :
    g.Related X (fun p => x p ⊓ y p) := by
  simp only [← LimitState.gradeQuotient_diff]
  exact g.gradeQuotient (g.pack hx hy) X X fun _ => diff _

lemma sup (hx : g.Related X x) (hy : g.Related X y) :
    g.Related X (fun p => x p ⊔ y p) := by
  simp only [← LimitState.gradeKernel_diff]
  exact g.gradeKernel (g.pack hx hy) X X fun _ => diff _

lemma clip (hx : g.Related X x) (l u : ℝ) :
    g.Related X (fun p => LimitState.clip l u (x p)) :=
  g.inf (g.sup hx (g.anchor X l)) (g.anchor X u)

end PP

namespace Center

variable (g : Center R) {x y : X.States id}

lemma D_eq (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    LimitState.D (x j) (y j) = LimitState.D (x j') (y j') := by
  rw [LimitState.D_via_inf, LimitState.D_via_inf]
  exact congrArg₂ _ (g.length_eq hx j j') (g.length_eq (g.inf hx hy) j j')

lemma le_iff (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    x j ≤ y j ↔ x j' ≤ y j' := by
  rw [LimitState.le_def, LimitState.le_def]
  exact eq_iff_eq_cancel_right.mpr (g.D_eq hx hy j j')

lemma eq_iff (hx : g.Related X x) (hy : g.Related X y) (j j' : J) :
    x j = y j ↔ x j' = y j' := by
  rw [le_antisymm_iff, le_antisymm_iff]
  exact and_congr (g.le_iff hx hy j j') (g.le_iff hy hx j j')

end Center

end

/-! ## The sampling lens -/

open Metric
local notation "𝔻" => closedBall (0 : ℂ) 1

/-- Where to sample in the specializing disks, and which minute inner
regions test stability of the center. -/
structure Lens (ι : Type) where
  Phase : Type
  sample : ι → Phase → ℂ
  mem : ∀ i p, sample i p ∈ 𝔻
  tiny : ι → ℝ → ℝ
  anti : ∀ i, Antitone (tiny i)

abbrev Lens.Tests (L : Lens ι) (J : Type) := J × (ι → L.Phase)

variable {R : DiagramScale ι J} {X : Wire R} {L : Lens ι}

/-- Boundary sampling of a disk family. -/
abbrev sample (L : Lens ι) (d : X.Family ℂ) : X.Family L.Phase :=
  fun j i p => d j i (L.sample i p)

/-- Conditions on a disk family. -/
structure Spot (L : Lens ι) (d : X.Family ℂ) : Prop where
  hol : ∀ j i, WHolo (d j i) 𝔻
  bounded : ∃ l u : ℝ, ∀ j i z, z ∈ 𝔻 → Caps l u (d j i z)
  center : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in R.U,
    ∀ z : ℂ, z ∈ 𝔻 → ‖z‖ ≤ L.tiny i C →
      R.weight i * dist (d j i z) (d j i 0) ^ 2 ≤ ε

def Spot.Pos (d : X.Family ℂ) : Prop :=
  ∃ u : ℝ, ∀ j i z, z ∈ 𝔻 → Caps 0 u (d j i z)

section

variable [StateSpace.Facts]

/-- Families realizing the boundary data. -/
def Samples {A : Type} (x : X.Family A) (a : X.States (Prod.fst (β := ι → A))) : Prop :=
  ∀ j p, StateFamily.Represents (fun i => x j i (p i)) (a (j, p))

/-- The calibrated-diagram interface: the two predicates, connected
by specialization through a disk. -/
structure SampleRelation (R : DiagramScale ι J) (L : Lens ι) where
  boundary : PP R (L.Tests J) Prod.fst
  center : Center R
  specialize {X : Wire R} {a} (ha : boundary.Related X a)
    (d : X.Family ℂ) (hd : Spot L d)
    (hbdr : Samples (sample L d) a)
    (b : X.States id) (hcenter : ∀ j, StateFamily.Represents (fun i => d j i 0) (b j)) :
    center.Related X b

end

/-! ## The underlying calibration predicate -/

def Positive {A : Type} (x : X.Family A) : Prop :=
  ∃ u : ℝ, ∀ j i p, Caps 0 u (x j i p)

/-- Uniform closeness on squared-distance scale. -/
def Close {A : Type} (x y : X.Family A) (ε : ℝ) : Prop :=
  ∀ j, ∀ᶠ i in R.U, ∀ p, R.weight i * dist (x j i p) (y j i p) ^ 2 ≤ ε

open scoped unitInterval

/-- A predicate of arithmetically synthesized boundary data and its tests.
Only concerned with samples with a fixed positive cap interval [0,T]
(the cap may vary with the data). -/
structure Calibration (R : DiagramScale ι J) (L : Lens ι) where
  Paired (X : Wire R) : X.Family L.Phase → Prop
  anchor (X : Wire R) (t : ℝ) (ht : 0 ≤ t) :
    Paired X (fun j i _ => (R.arena j i).anchor (X.lab i) t)
  tensor (X Y : Wire R) (x : X.Family L.Phase) (y : Y.Family L.Phase) :
    Positive x → Positive y →
    (Paired (X.prod Y) (fun j i p => x j i p ⊠ y j i p) ↔ Paired X x ∧ Paired Y y)
  run (X Y : Wire R) (x : X.Family L.Phase) (e : ∀ k, X k ≃+ Y k) :
    Positive x → Paired X x →
    Paired Y (fun j i p => run (e (R.k i)).toEquiv (x j i p))
  chord (X : Wire R) (x y : X.Family L.Phase) (t : I) :
    Positive x → Positive y → Paired X x → Paired X y →
    Paired X (fun j i p => chord (x j i p) (y j i p) t)
  approx (X : Wire R) (x : X.Family L.Phase) :
    Positive x →
    (∀ ε : ℝ, 0 < ε → ∃ y, Positive y ∧ Paired X y ∧ Close x y ε) →
    Paired X x
  test (X : Wire R) (d e : X.Family ℂ) :
    Spot L d → Spot L e → Spot.Pos d → Spot.Pos e →
    Paired X (sample L d) → Paired X (sample L e) →
    ∀ j j', R.eval (fun i => dist (d j i 0) (e j i 0) ^ 2) =
      R.eval (fun i => dist (d j' i 0) (e j' i 0) ^ 2)

/-- Any calibration supplies a relation between boundary and center samples. -/
class SampleCorrespondence : Prop where
  provides {ι J : Type} [StateSpace.Facts]
      (R : DiagramScale ι J) (L : Lens ι) (cal : Calibration R L) :
    ∃ S : SampleRelation R L, ∀ X x a, Positive x → cal.Paired X x → Samples x a →
      S.boundary.Related X a

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram
