module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.VehicleSelection
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wheel.WheelCaps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Vehicle motion: blank layer case

A blank pulse has width shrinking to zero in the unary slot. Lift its vacancy
to the wheel slot, and then to the year picker, where annual banding thus
covers it.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
open PIT Supply Pillar Wall Filter

variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L} {a : Appointment P}
variable {x : Pod S B} {i : v.Ramp x} {c : Caller x L}

variable {φ : Entry I x.P.Yaw}

private lemma shrinks {Y} (f : FreePulse x.edict.st φ Y) :
    HasWidth x.edict.st.U x.F Y 0 := by
  rw [← f.blank.1]
  exact f.approaches.congr (f.width.mono fun _ => Eq.symm)

private lemma shrinksWheel (w : WharfLe x.wharf v.wharf) {Y} (f : FreePulse x.edict.st φ Y) :
    HasWidth v.wheel.U v.F Y 0 := by
  have d := shrinks f
  rw [w.uf]
  exact ⟨d.supports.mono w.sub, d.current.mono fun _ h => h.mono w.sub, d.le, d.tendsto⟩

private lemma resetBlank (i : v.Ramp x) (w : WharfLe x.wharf v.wharf)
    {Y} (s : Spare v.st.U Y)
    (h : ∀ᶠ t in v.U.f, FreePulse x.edict.st φ (Y ∘ Prod.mk t)) :
    FreePulse v.st ((v.legacy i).entry φ) Y where
  approaches :=
    let d := h.exists.choose_spec.approaches
    let k := snd w
    ⟨d.supports.mono w.sub,(k.eventually d.current).mono fun _ g => g.mono w.sub,
      k.eventually d.le,d.tendsto.comp k⟩
  width := up w (h.mono fun _ g => g.width)
  blank := by
    obtain ⟨d,e⟩ := h.exists.choose_spec.blank
    refine ⟨d, ?_⟩
    change (v.legacy i).yaw φ.yaw = 0
    rw [e,map_zero]
  usage := by
    have a : ∀ᶠ t in v.U.f, Allowed v.wheel.U v.wheel.K v.F (Y ∘ Prod.mk t) :=
      h.mono fun _ g => w.allowed g.usage.toAllowed
    exact ⟨⟨(UFrame.eventually_prod _).mpr (a.mono fun _ g => g.valid),
      (UFrame.eventually_prod _).mpr (a.mono fun _ g => g.fits)⟩,
      up w (h.mono fun _ g => g.usage.regular),
      Eventually.of_forall fun _ _ _ => trivial,s⟩

namespace Passenger
variable [OpenWater] (h : Passenger a i c)
include h

private lemma pulse (k : v.Pick) {m : Motion v.machine 1} (room : Footroom m)
    {Y} (g : Pulse v.machine Y)
    (e : ∀ᶠ y in v.st.U.f, m y = Pulse.motion g y)
    (u : ∀ᶠ t in v.U.f, FreePulse x.edict.st φ (Y ∘ Prod.mk t) ∧
      Vacant x.edict.st L (Wheel.coin (Pulse.coin g (P.office k).toViewer) t)) :
    ((P.office k).orders v.st v.st.Open v.head).motion ((v.legacy i).entry φ) m := by
  have s : Spare v.st.U Y := room Y (e.mono fun _ d => d.symm ▸ rfl)
  have f := resetBlank i h.wharf s (u.mono fun _ => And.left)
  let d := Pulse.coin g (P.office k).toViewer
  have z : ∀ᶠ t in v.U.f, Vacant v.wheel L (Wheel.coin d t) :=
    u.mono fun _ ⟨free,vac⟩ => h.vacancy _ _ free.usage (shrinks free) vac
  refine (h.harbor k).patrol g _ f ?_ ?_ m e
  · have vac : Vacant v.st (P.office k).lamp d := Wheel.picker_vacant P k z
    exact fun _ _ _ mark _ fits => vac.kick_mark mark fits
  · intro y b zb l
    obtain ⟨_,_,ac,va,eq⟩ := (h.month k).slotDuty h.good h.lanes zb l
    rw [eq]
    exact ((Wheel.banded (h.month k) ac va).cover h.aboard h.pad
      (Turret.allowed_out f.usage.toAllowed) (Turret.buffered_out s.roleSpare)
      (u.mono fun _ gu => shrinksWheel h.wharf gu.1) z y).watches

lemma blank {n : ℕ} {m : Motion v.machine n} (room : Footroom m)
    (e : ∀ᶠ t in v.U.f, ∃ q, LayerLift i t m q ∧ Blank x.edict.st (c.office v.mask) φ q) :
    P.bids.motion ((v.legacy i).entry φ) m := by
  have en : n = 1 := by obtain ⟨_,_,_,b⟩ := e.exists; cases b; rfl
  subst n
  have eg : ∀ᶠ t in v.U.f, ∃ g : (Y : I → Tokens) × Pulse B Y,
      LayerLift i t m (Pulse.motion g.2) ∧ FreePulse x.edict.st φ g.1 ∧
      Vacant x.edict.st L (Pulse.coin g.2 (c.office v.mask).toViewer) := by
    refine e.mono fun t ⟨q,eq,b⟩ => ?_
    cases b with
    | pulse g _ f vac eo => exact ⟨⟨_,g⟩, eq.congr eo, f, vac⟩
  obtain ⟨g,hg⟩ := pickSome eg
  let g' : Pulse v.machine (fun y => (g y.1).1 y.2) :=
    fun y _ => (g y.1).2 y.2 (v.mask y.2)
  exact fun k => h.pulse k room g' (up h.wharf (hg.mono fun _ d => d.1)) (hg.mono fun _ d => d.2)

end Passenger
end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena
