module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Combine
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Device
public import OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard.Gantry
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Firing the two-bill fuse

A single calibration at high polarization pays for the entire curtain.
Isolates the Actor/Thrust→Session and Session→Sways inputs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement

open _root_.CategoryTheory DG Collapse Lab PIT Wall Chord Teller

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
open Calibration Kneeboard

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {b : Berth M D P} {n : ℕ}

namespace Letter

variable {a : b.feasible} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {t : Performance (b.scene.sec .full).C N}
    (h : Letter b n a .full)

include h

abbrev Push (e) :=
  b.B.Thrust P.footing.cone .full
    (turnbill b.bill h.on_.bond.accord.eff e) (P.desk.v e)

abbrev Board (b : Berth M D P) (a : b.feasible) (z : _) :=
  Gantry ((b.scene.sec .full).P.price z) ((b.till a).home.P.price z)
    (look b a .full) (b.till a).mark

def Wired (t : Performance (b.scene.sec .full).C N) : Prop :=
  ∀ {e f x y z}, h.Push e x → h.Push f y →
    z ∈ P.footing.cone.tube → Board b a z e f x y →
    Session t.action x y

lemma shows [Price.InitialAPI] {z} (hz : z ∈ P.footing.cone.tube) :
    (look b a .full).Shows ((b.scene.sec .full).P.price z)
      ((b.till a).home.P.price z) 1 :=
  (h.leg (P.footing.cone.tube_subset_ctube hz)).shows h.bench h.valid.bench hz
    (h.on_.bond.healthy.tube_footing hz)

theorem fuse [Price.InitialAPI] [SealLaw] [LocalAPI N] [SwayAPI N]
    [CurtainLaw N] [RecessLaw]
    (r : (b.scene.sec .full).Festive t)
    (w : h.Wired t)
    (run : ∀ {e f x y z}, Board b a z e f x y → Session t.action x y →
      Sways t.action ((b.scene.sec .full).P.price z)
        (recess (look b a .full) (b.till a).mark e)
        (recess (look b a .full) (b.till a).mark f) 8)
    {s} (v : P.dir.Eligible s) (q : Split P.dir.desk s) :
    charge b a .full s ∈ (b.scene.sec .full).curtain t := by
  obtain ⟨e,f,⟨_,u⟩,⟨_,u'⟩,zero,flat⟩ := h.split q
  obtain ⟨x,px,bx⟩ := h.thrust e
  obtain ⟨y,py,by_⟩ := h.thrust f
  obtain ⟨z,hz,d⟩ := climb h.valid.toReady h.on_.bond.healthy.tube_footing
    [e,f,(20:ℕ) • e,(20:ℕ) • f] (by norm_num : (0:ℝ) < 1 / 1000)
  have g : Board b a z e f x y :=
    ⟨h.valid.law,bx,by_,zero,flat,⟨_,h.shows hz⟩,d _ (by simp),d _ (by simp),
      d _ (by simp),d _ (by simp)⟩
  refine combine (Venue.staffed h.bench) r (fun _ hz => (h.ready.complete _ hz).price) hz
    (run g (w px py hz g)) (by decide) (RecessLaw.cover g) (h.through v).isCharge ?_ ?_
  · exact ⟨_,fun _ a X b => h.formula v.sound u X ⟨_,a,b⟩⟩
  · exact ⟨_,fun _ a X b => h.formula v.sound u' X ⟨_,a,b⟩⟩

end Letter
end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
