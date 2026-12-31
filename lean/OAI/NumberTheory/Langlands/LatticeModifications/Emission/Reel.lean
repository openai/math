module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Reels: probe data for comparisons

A reel specifies a packet for each test object and a matrix for each test
map. For example it could record the circuitry for a positive-pencil probe.
Here we state the primitive comparison needed on reels for specialization:
across each foot the packets, and arrows, should be matched via the lens
(compared at a chosen mask in each machine).

Strong form: comparison over an entire foot *simultaneously for all*
objects and arrows, including fallbacks for failed constructions
(e.g. durations beyond the reach of the present grid).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory Filter PIT

variable {I T : Type} [SmallCategory T]

/-- Raw test data in one component. -/
structure Frame (B : Bench) (R : Graded B.N Grade) (T : Type) [SmallCategory T] where
  packet : T → Pkt B.N Grade
  map {t u} : (t ⟶ u) → Mat R B.A (packet t) (packet u)

/-- Raw test data. -/
structure Reel (M : Machine I) (T : Type) [SmallCategory T] where
  packet : T → Batch M.N
  map {t u} : (t ⟶ u) → MX M (packet t) (packet u)

@[instance_reducible]
def Reel.frame {M : Machine I} (r : Reel M T) (i : I) (m : M.Mask i) :
    Frame (M.bench i) (M.R i) T where
  packet t := r.packet t i
  map f := (r.map f).val i m

variable [Serre.Available.{0}] {U : UFrame I}
variable {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
variable {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
variable {L : Lens e U e'}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

/-- A pair of matching frames. -/
structure Pair (C : L.Grade R R') (T : Type) [SmallCategory T] where
  packet : T → L.Pkt Grade
  l {t u} : (t ⟶ u) → Mat R B.A (packet t).left (packet u).left
  r (i : I) {t u} : (t ⟶ u) → Mat (R' i) (B' i).A ((packet t).right i) ((packet u).right i)
  rel {t u} (f : t ⟶ u) : C.MatRel (packet t) (packet u) (l f) (fun i => r i f)

namespace Pair
variable {C : L.Grade R R'} (p : Pair C T)

@[instance_reducible] def left : Frame B R T where
  packet t := (p.packet t).left
  map := p.l

@[instance_reducible] def right (i : I) : Frame (B' i) (R' i) T where
  packet t := (p.packet t).right i
  map := p.r i

end Pair

/-- Comparing two given frames at a lens. -/
def Match (C : L.Grade R R') (f : Frame B R T) (g : ∀ i, Frame (B' i) (R' i) T) : Prop :=
  ∃ p : Pair C T, p.left = f ∧ ∀ᶠ i in U.f, p.right i = g i

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
