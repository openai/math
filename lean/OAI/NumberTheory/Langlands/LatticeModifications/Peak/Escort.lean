module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Caller
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Appointment

/-!
# Request honoring a caller on a ramp

In addition to annual salaries in the appointment, ask for:

* Road: for any live unary direction each pick, imports a fee from some
  Orchard of at most the caller's dimension. Geometry fits. This
  orchard even allowed to depend on the direction and the pick.
* Every button winning on outer slices earns a voucher for the road.
* Mixed-sale test: Year ordinary words (trimmed), second word
  unary ordinary at every outer. This is a *fixed unary width*,
  with the voucher values approaching it on each slice.
* Solar: action pays the scale-shift, as coupon preimage.

See Vacancy for an additional criterion independent of caller.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Filter


variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}

namespace Arena
variable {v : Arena S B} {x : Pod S B} {L : Lamps B} {P : v.Envelope L}
variable {k : v.Pick} (a : Month P k) (i : v.Ramp x) (c : Caller x L)

structure ImportRoad (a : Month P k) where
  ρ : Type
  O : Orchard ρ
  j : O.Road a.O
  e : O.Note

namespace ImportRoad
variable {a}
variable (w : Qty) (b : x.P.Yaw)

/-- Condition on the road. No uniformity across directions required. -/
structure Good (d : ImportRoad a) : Prop where
  sound : d.O.Sound
  dim : d.O.dim ≤ c.dim
  mix : d.j.Mixable
  live : d.O.Live d.e.x d.e.a
  width : d.j.w d.e.x = a.q.shape (v.st.here w,0)
  fee : d.j.pull d.e.a = a.fee (i.map.yaw b)


/-- Buttons winning on outer slices earn vouchers for the road.
Winning should include any needed stack condition. -/
def Sponsors (d : ImportRoad a) :=
  ∀ (Y : v.Years → Tokens) (g : Button v.machine Y),
    (∀ᶠ t in v.U.f, c.win w b (Y:=Y ∘ Prod.mk t) (fun n => g (t,n))) →
    a.q.Voucher g d.j 0 d.e.x d.e.a

end ImportRoad

/-- Second word in Mixed authorization. Always evaluated on
Wheel at the unary station. -/
def Part (v : Arena S B) (x : Pod S B) (w : Qty) (Y : v.Years → Tokens) :=
  ∀ᶠ t in v.U.f,
    let A := Y ∘ Prod.mk t
    ∃ m, OrdMark x.edict.st w A m ∧ RoleSpare x.edict.st.U A ∧
      Approaches x.edict.st.U x.F (fun n => (A n).width) w

/-- Lift a cut to the Year station and a picker. -/
@[instance_reducible]
def Envelope.loft (P : v.Envelope L) (k) (Q : Plate L) : Plate (P.lamp k) :=
  fun y => Q y.2

def Mixed (P : v.Envelope L) (k) (i : v.Ramp x) (c : Caller x L) :=
  ∀ u d w b, v.m.zone u d → x.edict.head.live w b →
  ∀ A m Y, OrdMark v.st u A m → v.Part x w Y → Fits v.st A m Y →
  ∀ h h',
    Ble v.st (P.lamp k) m
      (fun n => ((P.office k).duo.cut d h).product (P.loft k (c.fee.cut b h'))
        n (A n) (Y n) (A n ∪ Y n))
      (fun n => ((P.office k).duo.cut (d + (v.legacy i).yaw b) (h || h')).cut n (A n ∪ Y n))

@[instance_reducible]
def solar (v : Arena S B) (f : Sun B) : Sun v.machine where
  act y _ := f.act y.2 (v.mask y.2)

/-- Solar action is effectively a bill preimage.
Can weaken the reverse direction if needed. -/
structure Preimage (f : Sun v.machine) (b : a.O.Fee) : Prop where
  sends {j A m} : a.q.Post j A m → ∀ d, a.O.Valid d →
    Annual.Goesν v.wide A m (f.image (P.office k).toViewer (a.q.plate j d)) (a.q.plate j (d+b))
  back {j A m} : a.q.Post j A m → ∀ d, a.O.Valid d →
    Annual.Goesν v.wide A m
      (f.preimage (P.office k).toViewer (a.q.plate j (d+b))) (a.q.plate j d)

/-- Test the solar action through a month. -/
structure Clears (d : v.m.Q.Yaw) (f : Sun v.machine) (kill : Bool) : Prop where
  level : ∃ t : ℝ, 0 ≤ t ∧ a.fee d = (fun _ => t) ∧ (kill = true → a.q.W ≤ t)
  duty : Preimage a f (a.fee d)

/-- Month companion to the caller. -/
structure Escort : Prop where
  road {w b} : x.edict.head.live w b →
    ∃ d : ImportRoad a, d.Good i c w b ∧ d.Sponsors c w b
  mixed : Mixed P k i c
  clears {b f kill} : c.rays b f kill → Clears a (i.map.yaw b) (v.solar f) kill

end Arena

namespace Caller
variable {x : Pod S B} {L : Lamps B} (c : Caller x L)

/-- Completeness, effectiveness and uniqueness of solar rays. -/
structure Noon : Prop where
  unique {b f g k l} : c.rays b f k → c.rays b g l → f = g
  eff {b f k} : c.rays b f k → x.edict.head.eff b
  full : ∃ K : ℚ, ∀ t : ℚ, 0 < t →
    ∃ f k, c.rays (t • x.P.bill x.P.desk.top) f k ∧ (K ≤ t → k = true)

end Caller
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
