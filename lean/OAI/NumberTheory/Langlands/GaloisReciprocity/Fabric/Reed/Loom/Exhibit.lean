module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FireLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Genesis
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.FurnaceAPI.FurnaceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.CameraAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PeelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.EmitAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.QuillPeel

/-!
# Locking the paired envelope construction to the camera
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

/-- Remaining ingredients to be supplied separately. -/
structure Trim : Prop where
  half (l : L.base.Lenses) : (L.canvas l).HalfLaw
  excess (l : L.base.Lenses) : (L.canvas l).Excess
  pad (l : L.base.Lenses) : (L.canvas l).Sound → (L.canvas l).Pad
  mantle (l : L.base.Lenses) : (L.canvas l).Sound → ((L.folio l) .low).Mantle

variable [EmitAPI] [Seat.PeelAPI]

open Filter in
theorem clings (l : L.base.Lenses) {P : (c.seat A).Peeler}
    (hp : P.Valid) (hk : c.Kilned A P) : (L.folio l).Clings P := by
  have C := Seat.PeelAPI.calculus (c.seat_valid A) hp
  intro s H X i x ε he
  have h := (L.r s).sticky_local C H (EmitAPI.peels hk hp) (L.pair s x).kin.here
  filter_upwards [eventually_gt_atTop (s.form X.thick).mass,h ε he] with w hw k
  have ha : (s.form X.thick).mass < w+H.mass := hw.trans_le (le_add_of_nonneg_right H.mass_nonneg)
  rwa [← (L.trail s x).eq hw,← (L.trail s x).eq ha] at k

variable [KilnAPI] [CameraAPI] [FurnaceAPI] [Surface.SamplingAPI]

theorem finish (trim : L.Trim) :
    ∃ F : Surface c.sky S, ∃ D : Deck (c.seat A) b F, ∃ P : (c.seat A).Peeler,
      F.Sound ∧ F.Sampling ∧ F.Excess ∧ F.Pad ∧
      D.Good ∧ P.Valid ∧ D.Clings P ∧ (D .low).Exposed ∧ (D .high).Fair ∧
      (D .low).Mantle := by
  obtain ⟨P,hp,hk⟩ := KilnAPI.kiln c A
  have v := c.seat_valid A
  have m : b.Valid := Braced.valid
  obtain ⟨l,hll,hlf,hx⟩ :=
    CameraAPI.install v m hp (L.slotLaw L.base.lens)
      (L.folio_good _ .low) (L.clings _ hp hk .low)
  -- installing simply changes lens argument
  change (L.canvas l).LensLaw at hll
  change (L.canvas l).FocusLaw at hlf
  change (L.folio l .low).Exposed at hx
  have slot := L.slotLaw l
  have dg := L.folio_good l
  have cling := L.clings l hp hk
  have fair (s : Side) : (L.folio l s).Fair := by
    cases s with
    | low => exact hx.honest.fair
    | high => exact CameraAPI.flip v m hp slot dg cling hx.honest c.slabLaw
  have gather (s) : (L.folio l s).Gathers :=
    CameraAPI.gathers v m hp slot (dg s) (cling s) (fair s)
  obtain ⟨hr,hp'⟩ := FurnaceAPI.pressure v A.uses m slot hll (L.ignite l) dg gather (L.envelopes l)
  have sound : (L.canvas l).Sound := ⟨slot,hll,hlf,trim.half l,hr,hp'⟩
  exact ⟨_, _, P, sound, sound.sampling, trim.excess _, trim.pad _ sound, dg, hp,
    cling,hx,fair _,trim.mantle _ sound⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
