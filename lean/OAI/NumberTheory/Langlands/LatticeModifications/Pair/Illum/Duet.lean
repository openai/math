module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-! # Duet of bare and paid viewers -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG Probe Lab
variable {I : Type} [Serre.Available.{0}]
variable (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode)
variable (t : XP.Narrow (f.years I)) (a : ℚ)
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a

variable (d : ℕ) (x : Qty) (b : ℚ) (v : Qty)

/-- Synchronized rails. -/
structure Tandem where
  bare : Track X₀ d x 0 v 0
  tag : Line ℚ (one d) → Entry I ℚ
  width (q) : (tag (ln d q)).width = x + q • v
  fee (q) : (tag (ln d q)).yaw = b
  cal : (Ruler.mk bare.ruler.reel tag).Calibrated (X₁).edict
    ⟨(X₁).head.label x b,fun _ => (X₁).head.label v 0⟩

variable {f U F m c t a d x b v}

@[instance_reducible]
def Tandem.paid (k : Tandem f U F m c t a d x b v) : Track X₁ d x b v 0 where
  s := _
  ruler := _
  calibr := k.cal
  quiet h := k.bare.quiet h
  width := k.width
  yaw q := by rw [smul_zero,add_zero]; exact k.fee q
  origin := rfl
  dir := rfl

/-- Joint extension through a full covering ruler. Shape of an Oriel
stereoscope with subrail. Used only at fee zero. -/
structure Prism (k : Tandem f U F m c t a d x b v) where
  route (w) : k.paid.s.route w = XP.railPath F (k.bare.s.route w)
  σ : Type
  [finite : Finite σ]
  dim : σ → ℕ
  ruler : Ruler ((f.years I).machine m) Idle (Line ℚ dim)
  tag : Line ℚ dim → Entry I ℚ
  width (i) : (tag i).width = (ruler.tag i).width
  zero (i) : (tag i).yaw = 0
  s : Stencil σ F
  s' : Stencil σ (Option F)
  spine (w) : s'.route w = XP.railPath F (s.route w)
  enters : s.route.Enters (orthant σ) F.cone
  covers : s.Covers F.cone
  cal : ruler.Calibrated (X₀).edict s
  cal' : (Ruler.mk ruler.reel tag).Calibrated (X₁).edict s'
  here (q) : ∃ i : Line ℚ dim, cal.pencil.f.obj i = k.bare.token q ∧
    cal'.pencil.f.obj i = k.paid.token q

attribute [instance] Prism.finite

variable (f U F m c t a d x b v)

structure Duet extends Tandem f U F m c t a d x b v where
  prism : b = 0 → Prism toTandem


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
