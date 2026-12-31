module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Moonlight

A reader detecting horizontal isos and equations via observation. Supply
both via a Monitor over a full Office (paid case) and directly through a
clear-glass reader (bare case).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
namespace Playbill

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (B : Playbill M D ι)

/-- Detecting horizontal isos and agreements after observation. -/
structure Moonlight (v : Viewer M) : Prop where
  unit {a b} (f : B.grove.edge a b) (d : D) (p : B.edict.Packet) :
    B.roll.live (a, d) p → B.roll.live (b, d) p →
    let t := (B.edgeMX (.horizontal f d) p).tape v.mask
    let x := (B.plate (a, d) p.val).tag.width
    t.Neutral B.edict.st v.lamp →
    (∀ P : Plate v.lamp, Squeeze B.edict.st x x P P → t.Fills B.edict.st P P) →
    IsIso (B.roll.stroke (.horizontal f d) p)
  agrees {a b} (f g : B.grove.edge a b) (d : D) (p : B.edict.Packet) :
    B.roll.live (a, d) p → B.roll.live (b, d) p →
    (∀ᶠ i in B.edict.st.U.f, v.map (B.edgeMX (.horizontal f d) p) i =
      v.map (B.edgeMX (.horizontal g d) p) i) →
    B.roll.stroke (.horizontal f d) p = B.roll.stroke (.horizontal g d) p

/-- Vacuum readings on the horizontal. Here glide is an unwhiskered
criterion on the shooting tape *before* attaching stamp and tester. -/
structure Rising : Prop where
  unit {a b} (f : B.grove.edge a b) :
    (B.grove.grain a).width = (B.grove.grain b).width →
    rank M B.edict.st.U (B.grove.grain a).box = rank M B.edict.st.U (B.grove.grain b).box →
    Tape.Glides (M := M) (a := (B.grove.grain a).box) (b := (B.grove.grain b).box)
      (fun i _ _ => f.shoot.val i) B.edict.st.U →
    ∀ d p, B.roll.live (a, d) p → B.roll.live (b, d) p → IsIso (B.roll.stroke (.horizontal f d) p)

end Playbill

open scoped Ac
variable {I D ι : Type} {M : Machine I} [Serre.Available.{0}]

namespace Monitor
variable {s : Station I} {o : Office M D} {r : Reader M D} {P}
  (w : Monitor (o.screen s) r (o.lease s) P)
  {a b : Sheet M.N D} (pa : P a) (pb : P b) {f : MX M a.box b.box}
include w pa pb

theorem unit_of_fills (ra : o.Rules s a) (rb : o.Rules s b)
    (h : (o.lease s).pass false a b f)
    (n : (f.tape o.mask).Neutral s o.lamp)
    (c : ∀ k, (f.tape o.mask).Fills s (o.rate a k) (o.rate b k)) :
    (r.map a b f).IsIso := by
  have t := w.square pa pb h
  have m : (o.airMap s f).Monic := by
    rw [← o.toViewer.tape_airMap]
    exact ((Tape.neutral_iff_air ..).mp n).monic
  have e k : (o.airMap s f).push (o.airRoom s a k) = o.airRoom s b k :=
    le_antisymm ((ra.pass_false_iff rb f).mp h k) ((ra.fills_iff rb _ k k).mp (c k))
  refine w.faithful.of_map_isIso (Mor.isIso_iff.mpr ⟨t.monic ?_, t.epic ?_⟩)
  · rw [w.lo, w.lo]
    change (o.airMap s f).pull (o.airRoom s b true) = _
    rw [← e, m.pull_push]; rfl
  · rw [w.hi, w.hi]; exact e _

theorem agree_of_lamp (h : (o.lease s).pass false a b f)
    {g} (k : (o.lease s).pass false a b g)
    (e : ∀ᶠ i in s.U.f, o.map f i = o.map g i) :
    r.map a b f = r.map a b g := by
  have e' : (o.screen s).map f = (o.screen s).map g := (air s o.lamp).map_congr e
  apply w.faithful
  apply (w.square pa pb h).unique
  rw [e']
  exact w.square pa pb k
end Monitor

namespace Playbill
variable [AddCommGroup D] {B : Playbill M D ι}

omit [Serre.Available] in
private theorem pass_horiz [CastLaw] {k} (h : B.Stocked k) {o : Office M D}
    (j : o.Laws B.edict) {a b d} (f : B.grove.edge a b) (p : B.edict.Packet)
    (ha : B.roll.live (a, d) p) (hb : B.roll.live (b, d) p) :
    (o.lease B.edict.st).pass false (B.plate (a, d) p.val) (B.plate (b, d) p.val)
      (B.edgeMX (.horizontal f d) p) :=
  h.cast.pass j.valid.toAdmits _ p ha hb

theorem moonlight_monitor [CastLaw] {k} (h : B.Stocked k) (pad : 0 ≤ B.edict.st.pad) (o : Office M D)
    (j : o.Laws B.edict)
    (w : Monitor (o.screen B.edict.st) B.reader (o.lease B.edict.st)
      (Valuable B.edict.st B.edict.head))
    (r : o.duo.Rates B.edict.st B.edict.head)
    (s : o.duo.Strict B.edict.st) :
    Moonlight B o.toViewer where
  unit {a b} f d p ha hb n c := by
    have pa := (h.lit ha).valuable pad h.basic.heading
    have pb := (h.lit hb).valuable pad h.basic.heading
    have pf := pass_horiz h j f p ha hb
    have u := w.unit_of_fills pa pb (j.rules pa) (j.rules pb) pf
    refine ⟨u n ?_⟩
    intro k
    unfold Office.rate
    have eq : (B.plate (b, d) p.val).tag.yaw = (B.plate (a, d) p.val).tag.yaw :=
      (B.plate_yaw ..).trans (B.plate_yaw ..).symm
    rw [eq]
    exact c _ (s _ _ (r.zone ha) k)
  agrees {a b} f g d p ha hb e :=
    w.agree_of_lamp ((h.lit ha).valuable pad h.basic.heading) ((h.lit hb).valuable pad h.basic.heading)
      (pass_horiz h j f p ha hb)
      (pass_horiz h j g p ha hb) e

end Playbill

namespace Viewer.ClearGlass
variable {s : Station I} {v : Viewer M} (c : v.ClearGlass) {a b : Sheet M.N D}
  (ha : v.Bounded s a.box) (hb : v.Bounded s b.box)

theorem carries_air (f : MX M a.box b.box) :
    (c.af s).Carries (c.iso s a ha).symm (c.iso s b hb).symm
      ((v.reader s.U).map a b f) (v.airMap s f) := by
  unfold AF.Carries
  rw [← (c.iso s a ha).hom_isIso.cancel_left]
  simp only [IsoA.symm]
  rw [← Mor.seq_assoc, ← c.natural s ha hb]
  simp

include c ha hb

theorem unit_of_neutral (f : MX M a.box b.box) :
    (f.tape v.mask).Neutral s v.lamp → ((v.reader s.U).map a b f).IsIso :=
  fun h => ((c.carries_air ha hb f).isIso_iff (c.path.beam_faithful _)).mp ((Tape.neutral_iff_air ..).mp h)

theorem agrees_of_lamp (f g : MX M a.box b.box) (e : ∀ᶠ i in s.U.f, v.map f i = v.map g i) :
    (v.reader s.U).map a b f = (v.reader s.U).map a b g :=
  ((c.carries_air ha hb f).eq_iff (c.carries_air ha hb g) (c.path.beam_faithful _)).mp
    ((air s v.lamp).map_congr e)

end Viewer.ClearGlass

namespace Playbill
variable [AddCommGroup D] {B : Playbill M D ι} {v : Viewer M}

/-- Bare case. Boundedness needed only on readings, e.g. from all Valuables
via `Stocked.lit`. -/
theorem moonlight_glass (eq : B.reader = v.reader B.edict.st.U) (c : v.ClearGlass)
    (h : ∀ x p, B.roll.live x p → v.Bounded B.edict.st (B.plate x p.val).box) :
    Moonlight B v where
  unit {a b} f d p ha hb n _ := by
    refine ⟨?_⟩
    change Mor.IsIso (B.reader.map _ _ (B.edgeMX (.horizontal f d) p))
    rw [eq]
    exact c.unit_of_neutral (h _ _ ha) (h _ _ hb) _ n
  agrees {a b} f g d p ha hb e := by
    change B.reader.map _ _ (B.edgeMX (.horizontal f d) p) =
      B.reader.map _ _ (B.edgeMX (.horizontal g d) p)
    rw [eq]
    exact c.agrees_of_lamp (h _ _ ha) (h _ _ hb) _ _ e
end Playbill
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
