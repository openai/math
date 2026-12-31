module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleMotor
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Peak vehicle: branch on selection type

A selected motion in the year legacy convoy can vary on both coordinates.
Branch (eventually in outer/year index) into one of three types of orders in
the unary slot. In addition the motion has uniform spare buffer for any
words realizing its top gains: this follows before branching, by spareness
of the underlying unary convoy itself!
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

variable {n : ℕ}

/-- Pick dependent eventual witnesses, if we have defaults for exceptional
indices. -/
lemma pickEach {α : Type*} {β : α → Type*} {f : Filter α}
    (x : ∀ i, β i) {p : ∀ i, β i → Prop}
    (h : ∀ᶠ i in f, ∃ y, p i y) :
    ∃ y : ∀ i, β i, ∀ᶠ i in f, p i (y i) := by
  classical
  refine ⟨fun i => if e : ∃ y, p i y then e.choose else x i, h.mono fun i e => ?_⟩
  simp only [dite_eq_left e]
  exact e.choose_spec

lemma pickSome {α β : Type*} {f : Filter α} [NeBot f] {p : α → β → Prop}
    (h : ∀ᶠ i in f, ∃ y, p i y) :
    ∃ y : α → β, ∀ᶠ i in f, p i (y i) := by
  obtain ⟨_, y, _⟩ := h.exists
  exact pickEach (fun _ => y) h

def LayerLift (i : v.Ramp x) (t : v.turret.T) (m : Motion v.machine n) (q : Motion B n) :=
  ∀ᶠ j in x.edict.st.U.f, m (t,j) = (v.legacy i).upHop (q j)

lemma LayerLift.congr {t m} {q q' : Motion B n} (h : LayerLift i t m q)
    (e : ∀ᶠ j in x.edict.st.U.f, q j = q' j) :
    LayerLift i t m q' :=
  (e.and h).mono fun _ ⟨e1,e2⟩ => e1 ▸ e2

def Footroom (m : Motion v.machine n) :=
  ∀ A, (∀ᶠ y in v.st.U.f, (m y).gain ⊤ = deg (A y)) → Spare v.st.U A

namespace Passenger
variable (h : Passenger a i c)
variable {d : Convoy B x.P.Yaw n} (can : x.edict.loom.Candidate d)
variable {m} (sel : ((v.legacy i).convoy d).Selects v.st.U m)
include h can sel

lemma layers :
    ∀ᶠ t in v.U.f, ∃ q, LayerLift i t m q ∧ x.orders.motion d.fee q := by
  have e := (UFrame.eventually_prod _).mp sel
  rw [h.wharf.uf] at e
  refine e.mono fun t ht => ?_
  let m₀ : Motion B n := fun j => ⟨(m (t,j)).ped, (m (t,j)).gain, fun _ {_ _} _ => 0⟩
  have eq : ∀ᶠ j in x.edict.st.U.f, ∃ a,
      m (t,j) = (v.legacy i).upHop a ∧ ∃ k, d.hop j k = a :=
    ht.mono fun j ⟨k,ek⟩ => ⟨d.hop j k, ek.symm, k, rfl⟩
  obtain ⟨q,hq⟩ := pickEach m₀ eq
  exact ⟨q,hq.mono fun _ => And.left, can.motion q (hq.mono fun _ => And.right)⟩

lemma footroom : Footroom m := by
  have spare : Spare v.st.U ((d.board.obj ⊤).box.use ∘ Prod.snd) :=
    (h.wharf.roles_up (can.ok ⊤).usage).spare
  intro A ha
  refine spare.mono ?_
  have lift := snd h.wharf
  filter_upwards [ha, sel, lift.eventually can.sound, lift.eventually (can.ok ⊥).term,
      lift.eventually (can.ok ⊤).term] with y hy he hs hb ht
  obtain ⟨k, ek⟩ := he
  rw [← ek] at hy
  change (d.hop y.2 k).gain ⊤ = deg (A y) at hy
  have e : CatWords (PIT.word (((d.board.obj ⊥).box y.2).term k)) (A y)
      (PIT.word (((d.board.obj ⊤).box y.2).term k)) := by
    apply deg_cat
    rw [(hb k).1,(ht k).1]
    change ((d.base.box y.2).term k).g + (d.hop y.2 k).gain ⊥ + _ =
      _ + (d.hop y.2 k).gain ⊤
    rw [(hs k).1.bot, add_zero, hy]
  exact e.right.trans ((d.board.obj ⊤).box.subset_use y.2 k)

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
