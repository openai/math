module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.RampYear
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Saddle
public import OAI.NumberTheory.Langlands.LatticeModifications.Ledger.Heading

/-!
# Peak scene ABI

Each side has a unary counter, direction and tester. Use **literal**
common machine. All ramps use the mask of their scene. Orders get filled
only after fixing the scene.

Unary heading is required to be the specified one (on labels *and*
the live domain). This is imposed literally: `Pod.edict` computes the
heading, so an attendee can choose the remaining wharf and orders fields.
No rating duties yet.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Lab Wall


variable {r : Roster} {I : Type}

/-- One unary slot. -/
structure Pod (S : Shape r) (B : Machine I) where
  wharf : Wharf B
  P : Counter S wharf.st.F
  H : wharf.st.F → ℚ
  orders : Orders B P.Yaw

variable {S : Shape r} {B : Machine I}

abbrev Pod.F (x : Pod S B) := x.wharf.st.F

@[instance_reducible]
def Pod.edict (x : Pod S B) : Edict B x.P.Yaw x.P.ι :=
  ⟨x.wharf,x.orders,x.P.ledger.heading⟩

/-- Shared scene. Saddle ramps specified separately. The wharf
(region, roles, test station) here is **before** going up the turret.
The actual tester wharf will use `turret.wharf`. -/
structure Arena (S : Shape r) (B : Machine I) where
  wharf : Wharf B
  turret : Turret
  mask : ∀ i, B.Mask i
  m : Mount S wharf.st.F

namespace Arena
variable (v : Arena S B)
abbrev F := v.wharf.st.F
abbrev U := v.turret.U
abbrev Yaw := v.m.Yaw v.U
abbrev head := v.m.head v.U

/-- Order proposals for Peak. -/
abbrev Bids := Orders (v.turret.machine B) v.Yaw

@[instance_reducible]
def edict (a : v.Bids) :=
  Edict.mk (v.turret.wharf v.wharf) a v.head

/-- Geometry ramp for importing the slot. -/
structure Ramp (x : Pod S B) where
  map : x.P.Map v.m.Q

def legacy {x : Pod S B} (i : v.Ramp x) : Legacy v.turret B x.P.Yaw v.Yaw where
  mask := v.mask
  yaw := v.m.convert i.map v.U

/-- Import commitment of peak orders. -/
abbrev Linked {x : Pod S B} (i : v.Ramp x) (a : v.Bids) :=
  (v.legacy (x:=x) i).Link x.edict (v.edict a)

end Arena

/-- Adding pair metadata. The aperture price overhead coefficient
is `C` per slot; the split clearance lemma uses `C+1`. -/
structure Duo (x y : Pod S B) (v : Arena S B) where
  saddle : Saddle v.m x.P y.P
  C : ℚ

namespace Duo
variable {x y : Pod S B} {v : Arena S B} (p : Duo x y v)

abbrev left : v.Ramp x := ⟨p.saddle.left⟩
abbrev right : v.Ramp y := ⟨p.saddle.right⟩

structure Fits : Prop where
  saddle : p.saddle.Good x.H y.H p.C
  left : WharfLe x.wharf v.wharf
  right : WharfLe y.wharf v.wharf

def flip : Duo y x v := ⟨p.saddle.flip,p.C⟩

lemma Fits.flip {p : Duo x y v} (h : p.Fits) : p.flip.Fits where
  saddle := h.saddle.flip
  left := h.right
  right := h.left

end Duo

namespace Arena

variable {v : Arena S B} {x : Pod S B} {i : v.Ramp x} {a : v.Bids}

/-- Legacy criterion at one slot; after the three special movement
duties, the rest is formal. -/
theorem linked (r : v.m.IsRamp i.map) (w : WharfLe x.wharf v.wharf)
    (shot : ∀ {b p f}, x.edict.program.ok p → x.orders.fired b p f →
      a.fired b ((v.legacy i).sheet p) ((v.legacy i).act f))
    (apart : ∀ {n} {d : Fin n → _}, x.orders.apart d →
      a.apart ((v.legacy i).yaw ∘ d))
    (motion : ∀ {n} (c : Convoy B _ n), x.edict.loom.Candidate c →
      ∀ m, ((v.legacy i).convoy c).Selects (v.edict a).st.U m →
        a.motion ((v.legacy i).entry c.fee) m) :
    v.Linked i a where
  frame := congrArg v.turret.frame w.uf
  obj h := ⟨w.parcel _ h.toParcel, trivial⟩
  legal h := ⟨w.uses _ h.1,Filter.Eventually.of_forall fun _ _ _ _ => trivial⟩
  relief h := r.eff _ h
  shot := shot
  apart := apart
  motion := motion

end Arena

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
