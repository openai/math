module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue

/-!
# Scalars

A scalar is a passive arrow between unit wires. It can vary by mask.
It gives a shot to unit carrying a yaw. The standard order to pay a yaw
`d` declares:
* the pulse (1-motion), to invert the scalar while conveying this yaw;
* optionally, to kill the scalar as an arrow conveying yaw zero.
The latter kills relief in the tester.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D : Type} {M : Machine I}

/-- Passive scalar schedule. -/
structure Sun (M : Machine I) where
  act (i : I) : M.Mask i → Mor (tUnit (M.N i)) (tUnit (M.N i))

namespace Sun
variable (a : Sun M)

def active (i : I) (j) :=
  (M.bench i).F.map (a.act i j)

def pulse : Pulse M (fun _ => ∅) :=
  scalarPulse a.active

def shot : Shot M (Batch.unit M.N) :=
  fun i j => fun _ _ =>
    (Car.pure _ _ (a.active i j)).regrade (sub_zero _).symm

variable [AddCommGroup D]

/-- Orders to pay d at a scalar, optionally also kill. -/
structure Emits (U : UFrame I) (r : Orders M D) (d : D) (kill : Bool := false) : Prop where
  pulse : r.Pulses U (.pure d) a.pulse
  kill : kill = true → r.fired true 1 a.shot

variable (U : UFrame I) (p : D → Sun M → Bool → Prop)

inductive MotionOrder : {n : ℕ} → Entry I D → Motion M n → Prop
| ray (a : Sun M) (d q kill) : p d a kill →
    (∀ᶠ i in U.f, q i = Pulse.motion a.pulse i) →
    MotionOrder (.pure d) q

inductive ShotOrder : Bool → (b : Sheet M.N D) → Shot M b.box → Prop
| block (a : Sun M) (d) : p d a true → ShotOrder true 1 a.shot

@[instance_reducible]
def orders : Orders M D where
  motion := MotionOrder U p
  fired := ShotOrder p

end Sun

namespace Sun
variable (a : Sun M) [AddCommGroup D]

/-- Action at a wire. -/
def acts (v : Viewer M) (i : I) (X : M.N i) :=
  (v.lamp i).eval.map ((tLUnit X).inv ≫ₐ a.act i (v.mask i) ▷ₐ X ≫ₐ (tLUnit X).hom)

def image (v : Viewer M) (P : Plate v.lamp) : Plate v.lamp :=
  fun i A => (a.acts v i _).push (P.cut i A)

def preimage (v : Viewer M) (P : Plate v.lamp) : Plate v.lamp :=
  fun i A => (a.acts v i _).pull (P.cut i A)

/-- Approval assay for a scalar. -/
structure Pays {ι : Type} (s : Station I) (h : Heading D ι)
    (o : Office M D) (d : D) (kill : Bool) : Prop where
  raises : o.duo.Raises 0 d
  sends {x b} : o.duo.zone x b → ∀ k,
    OrdLE s x (a.image o.toViewer (o.duo.cut b k)) (o.duo.cut (b+d) k)
  kills {x b} : o.duo.zone x b → kill = true →
    OrdLE s x (a.image o.toViewer (o.duo.hi b)) (o.duo.lo b)
  epi {x b} : h.live x b → h.live x (b+d) →
    OrdLE s x (o.duo.hi (b+d)) (a.image o.toViewer (o.duo.hi b) ⊔ o.duo.lo (b+d))
  mono {x b} : h.live x b → h.live x (b+d) →
    OrdLE s x (o.duo.hi b ⊓ a.preimage o.toViewer (o.duo.lo (b+d))) (o.duo.lo b)

end Sun

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
