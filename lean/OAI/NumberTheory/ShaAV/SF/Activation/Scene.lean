module

public import OAI.NumberTheory.ShaAV.SF.ActData
public import OAI.NumberTheory.ShaAV.SF.Layout
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaFiniteness.Ops.Model

/- Modified from ShaFiniteness.Activation.Scene; see also credits in ShaFiniteness. -/

/-!
# Scene for activation

The simultaneous choices at which the switch flags and charge are produced:
model, scale, layout, and joint tags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV}

structure SceneV (d : ActDataV u) where
  S : Model d.script
  menu : targetMenu ≤ S.menu
  q : ℚ
  M : Type
  α : Type
  l : LayoutV u M
  tag : VPlace d.K d.arena.p → M → α
  balanced (v) : Balanced (tag v ∘ l.mark)
  entropy_lo : u.h ≤ Real.log (Nat.card α)
  entropy_hi : Real.log (Nat.card α) ≤ u.L ^ (0.001:ℝ) * u.h

namespace SceneV
variable {d : ActDataV u} (c : SceneV d)

abbrev slot : c.S.menu := ⟨actSlot c.q, c.menu (actSlot_mem _)⟩

abbrev P := c.S.slot c.slot

abbrev Cut := c.P.obj.Cut

/-- Slot flags. -/
abbrev Flag := F c.Cut

theorem full : c.P.Full := c.S.full _

theorem vol : c.P.obj.vol = (actSlot c.q).width := c.S.slot_vol _

def marker (v : VPlace d.K d.arena.p) : c.S.State := c.S.meter.f u.base (c.tag v ∘ c.l.mark)

/-- Tag charge target, without cash. -/
def target (v : VPlace d.K d.arena.p) : c.S.State := dil (scale c.q * u.P * u.L) (c.marker v)

@[money_unfold] def cash : ℝ := scale c.q * u.P ^ 2 * u.L

def signal : c.S.State := dil (√u.g)⁻¹ (c.S.meter.read c.l.y)

/-- Flag realization in the activation slot. -/
abbrev showFlag (x : c.S.State) : c.Flag := pushF (c.S.realize c.slot) x

/-- The branchwise tag read by the charge at a given horizontal embedding. -/
def key (w : FinEmb d.K d.arena.p) (σ : d.script.Br) : c.M → c.α :=
  c.tag (VPlace.mk (w.comp σ))

end SceneV
end OAI.NumberTheory.ShaFiniteness.Activation
