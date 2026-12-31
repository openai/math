module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.HalfPlate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.FeeAnchor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.LetterSalary
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.PrefixOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SlotLaw.ExcessProof

/-!
# Slot plates on the canvas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

include L in
theorem energy_form (p : Profile c.sky.G) : c.sky.energy (s.form p) = c.sky.energy p := by
  cases s with
  | low => rfl
  | high => exact (dual_energy _ _ _ L.ne' p).symm

theorem scalar_bill (hX : X.Regular) (m : Y.Starts X) (e : Y.side = X.side) :
    (L.base.fee X).bill (L.base.into m (A := i) ⊤) = X.scalarBill Y := by
  obtain ⟨w, hw⟩ := exists_gt (X.side.flip.form X.thick).mass
  have hw' : (X.side.flip.form Y.thick).mass < w := by
    rw [Side.mass_form, ← e]
    rw [Side.mass_form] at hw
    exact (m.otherMass e).trans_lt hw
  have hp := salary (X := b.spark i) c A hw' (b.r.rank_tile i)
  change (c.seat A).ht (b.r.tile i) w ((c.seat A).slot (b.r.tile i) _ _) = _ at hp
  have h := L.good X.side.flip
  rw [← h.read_top hw', ← h.read_into m hw, opposite_price h L.law hX hw,
    L.energy_form, L.law.len_eq, Side.mass_congr _ (L.law.occ_into_top m),
    Side.mass_form, Side.moment_form, Side.flip_flip, ← e] at hp
  rw [← EReal.add_sub_cancel_right (a := (L.base.fee X).bill _)
    (b := (w - X.otherMass) * Y.mass), Shape.mass, hp,
    Shape.scalarBill, sub_eq_add_neg, ← EReal.coe_neg, add_assoc, ← EReal.coe_add]
  congr 2
  unfold Shape.mass Shape.otherMass
  ring

variable [Bend]

theorem plate (hX : X.Regular) : L.base.Plate X where
  anchored := anchored (L.good _) L.law hX
  scalar m e := (L.scalar_bill hX m e).symm.le
  plate := L.replica

theorem excess (l : L.base.Lenses) : (L.canvas l).Excess := by
  apply (L.slotLaw l).excess
  intro X hx
  have h := L.plate hx
  exact ⟨h.anchored, h.scalar, h.plate⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
