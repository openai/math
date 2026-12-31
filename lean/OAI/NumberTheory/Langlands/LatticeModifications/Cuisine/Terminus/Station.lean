module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch

import OAI.NumberTheory.Langlands.AFBasic

/-!
# Earnings formulas at stations

Numeric campaign assembled from a recipe and two credits at one pose.

`Steady`: the credit is preserved by each neutral tape between tandems
at this width. Thus it is preserved by any (in particular hardy)
tape current between ships through such tandems.

`Compares`: the credit is matched across bridge spots.

`Tracks`: the difference statistic on ships pays a given α times meal length.
In particular
* `α = 0`: covers;
* trivial (bottom) second credit: value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}


open Stereo

/-! Movement assumptions. -/

abbrev Mark (x : Lot K I) :=
  (a : Batch x.M.N) → Sb (meal x.U x.v.lamp a)

abbrev Fleet (x : Lot K I) (t : Twin) :=
  Tandem x.hedge.st x.v.lamp {t.x} {t.y}

def Steady (x : Lot K I) (t : Twin) (q : Qty) (S : Mark x) :=
  ∀ {a b}, Fleet x t q a → Fleet x t q b → ∀ f : Tape x.M a b,
    (mealMap x.U x.v.lamp f).IsIso →
    (mealMap x.U x.v.lamp f).push (S a) = S b

def Compares (B : Bight x y) (q : Qty) (S : Mark x) (T : Mark y) :=
  ∀ {a w d c b i}, Ship x q a w d c → B.spots a b i → Paints B.L B.R i (S a) (T b)

variable {t : Twin} {q : Qty} {S T : Mark x} {S' T' : Mark y}


theorem Steady.current (s : Steady x t q S) {firm a b i}
    (w : Current x.hedge.st x.v.lamp firm (Fleet x t q) a b i) :
    i.hom.push (S a) = S b := by
  refine w.push S ?_
  rintro a b ha hb i ⟨f,h,_⟩
  have iso := i.hom_isIso
  rw [← h] at iso ⊢
  exact s ha hb f iso

theorem steady_bot (x : Lot K I) (t : Twin) (q : Qty) :
    Steady x t q (fun _ => ⊥) :=
  fun _ _ _ _ => Mor.push_bot _

theorem compares_bot (B : Bight x y) (q : Qty) :
    Compares B q (fun _ => ⊥) (fun _ => ⊥) := by
  intro a w d c b i _ _
  rw [Paints, AF.sub_bot, AF.sub_bot, Mor.push_bot]

/-- Positive equal-charge ships are connected by hardy currents. -/
def Moored (x : Lot K I) (t : Twin) (q : Qty) :=
  ∀ {a w d c b w' d'}, Ship x q a w d c → Ship x q b w' d' c → 0 < c →
    ∃ i, Current x.hedge.st x.v.lamp True (Fleet x t q) a b i

/-- Scalar transport assumption at one station. -/
structure Dock (x : Lot K I) (t : Twin) (r : Recipe x.U x.v.lamp Z)
    (wide : Qty → Prop) extends Geo x where
  white {q : Qty} : wide q → White x q
  moored {q : Qty} : wide q → Moored x t q
  switches : Switching x.hedge.st t r wide


variable [GeneralizedBooleanAlgebra Z]
variable {r : Recipe x.U x.v.lamp Z} {r' : Recipe y.U y.v.lamp Z}
variable {wide : Qty → Prop} (X : Dock x t r wide) (Y : Dock y t r' wide)

def tally (x : Lot K I) (r : Recipe x.U x.v.lamp Z) (Ω : Z) (q : Qty)
    (S T : Mark x) (a : Batch x.M.N) :=
  difference Ω (r.k q a) (S a) (T a)

include X in
theorem Dock.regular (Ω : Z) (h : wide q) (s : Steady x t q S) (u : Steady x t q T) :
    Regular x q (tally x r Ω q S T) where
  small := difference_small Ω
  same v v' pos := by
    obtain ⟨i, w⟩ := X.moored h v v' pos
    exact difference_iso Ω i (s.current w) (u.current w) (X.switches h v v' w)

def Tracks (x : Lot K I) (r : Recipe x.U x.v.lamp Z) (Ω : Z) (q : Qty)
    (S T : Mark x) (α : ℝ) : Prop :=
  Formula x q (tally x r Ω q S T) α

variable {B : Bight x y} (G : Bridge B)
variable (pass : B.Pass wide r r')

include X Y G pass in
/-- Paid value or carriage moves across a bare recipe comparison. -/
theorem tracks_iff (Ω : Z) (h : wide q) {α : ℝ}
    (s : Steady x t q S) (s' : Steady y t q S') (cs : Compares B q S S')
    (u : Steady x t q T) (u' : Steady y t q T') (cu : Compares B q T T') :
    Tracks x r Ω q S T α ↔ Tracks y r' Ω q S' T' α := by
  refine formula_iff X.toGeo Y.toGeo G (X.white h) (X.regular Ω h s u)
    (Y.regular Ω h s' u') ?_
  intro a w d c b i v _ spot
  exact (cs v spot).difference_eq G.left G.right Ω (cu v spot) (pass h v spot)

def TracksValue (x : Lot K I) (r : Recipe x.U x.v.lamp Z) (Ω : Z) (q : Qty)
    (S : Mark x) (α : ℝ) : Prop :=
  Tracks x r Ω q S (fun _ => ⊥) α

include X Y G pass in
theorem tracksValue_iff (Ω : Z) (h : wide q) {α : ℝ}
    (s : Steady x t q S) (s' : Steady y t q S') (cs : Compares B q S S') :
    TracksValue x r Ω q S α ↔ TracksValue y r' Ω q S' α :=
  tracks_iff X Y G pass Ω h s s' cs (steady_bot _ _ _) (steady_bot _ _ _) (compares_bot _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
