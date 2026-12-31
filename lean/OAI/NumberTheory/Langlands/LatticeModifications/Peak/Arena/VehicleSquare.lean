module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor

/-!
# Vehicle squares

At each picker, separate square fees by annual billing. This also
imports the caller's apart orders along the ramp, since disjointness
of fees goes forward.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

variable [Bakery.Kit]

lemma Motor.separates (h : Motor a) (k : v.Pick) {d : Fin 2 → v.m.Q.E}
    (w : v.m.Q.desk.apart (d 0) (d 1)) :
    (P.office k).Separates v.st v.st.Open v.head (fun j => v.m.bill v.U (d j)) := by
  have g : ((a.month k).booth v.sight).Separates
      v.wide v.st.Open v.sight.head (fun j => v.m.bill v.U (d j)) :=
    ((h.month k).charged h.good h.lanes v.sight).separates w _
  rw [(h.month k).office] at g
  exact ⟨fun _ => (v.m.accord _).eff _, fun z A m e => g.sep z A m (widen_ord e)⟩

lemma Motor.squares (h : Motor a) {n} (d : Fin n → v.Yaw)
    (s : v.m.Q.Squares (v.m.bill v.U) d) :
    P.edict.apart d := by
  cases s with
  | mk w => exact fun k => h.separates k w

lemma Passenger.apart (h : Passenger a i c) {n} {d : Fin n → x.P.Yaw}
    (s : x.orders.apart d) :
    P.edict.apart ((v.legacy i).yaw ∘ d) := by
  apply h.squares
  cases h.calls.apart s with
  | @mk δ w =>
    let f := h.ramp.good.deskHom h.good.healthy
    have e : (v.legacy i).yaw ∘ (fun j => x.P.bill (δ j)) =
        fun j => v.m.bill v.U (f.depth (δ j)) :=
      funext fun j => h.ramp.convert_bill _ _
    rw [e]
    exact .mk (δ := f.depth ∘ δ) (f.apart w)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
