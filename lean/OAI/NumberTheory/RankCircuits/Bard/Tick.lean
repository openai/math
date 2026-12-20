module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Gate
public import OAI.NumberTheory.RankCircuits.Harp.Carry
public import OAI.NumberTheory.RankCircuits.Carillon.Knock
public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Choice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open Arena Dynamo Harp Hearth ScaleSeq
variable
  (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open ScaleSeq Stencil MatTrop
variable {g : Scale} {r : Row} {t : ℝˢ} {X Y : z.Z.Pt}
  {Z : Pin → z.Z.Pt} {L : Loss z.Z}
  {v : Cols} {q : ℝˢ} {T : Pick z.E} {s : Stencil} {x y : Vec}

local notation "ρ" => topS.res
open Instrument
variable {τ : ℝˢ}

/-- Charge with retention. -/
abbrev tickFee (r : Row) (t τ : ℝˢ) (L : Loss z.Z) :=
  ρ τ • (L + ρ hedge • z.rowSum r t)

/-- Admissible duration. -/
@[trop_unfold] def TickSpan (g : Scale) (τ : ℝˢ) :=
  0 < τ ∧ g.Mod τ ∧ g.Mod τ⁻¹

theorem mute_tick (l : Loss.Mute z.sounds L) :
    Loss.Mute z.sounds (z.tickFee r t τ L) :=
  (l.add ((z.mute_dense _).smul _)).smul _

theorem mute_query (p : Priced T) :
    Loss.Mute z.sounds (z.rowQuery r v T q) :=
  z.mute_peep _ p _

theorem drains {M} (l : Loss.Mute z.sounds M) :
    z.harp.Drains X (M.prox .unary (fun _ => X)) :=
  fun i => by
    simpa only [Weights.E_const] using
      z.mutual_prox (z.mute_dense i) l .unary (fun _ => X)

theorem drains_knock :
    z.harp.Drains X (z.harp.knock r t x τ X) :=
  z.drains (z.mute_tick (z.mute_dense _))

theorem tick_apply (pg : Zone g) (a : TickSpan g τ) (L : Loss z.Z) (Y) :
    z.tickFee r t τ L Y = ρ τ * (L Y + ρ hedge * z.rowSum r t Y) := by
  rw [tickFee, Loss.smul_apply, Loss.add_apply, Loss.smul_apply,
    max_eq_left (show 0 ≤ ρ τ by rtrop),
    max_eq_left (show 0 ≤ ρ hedge by rtrop)]

theorem tick_split :
    z.tickFee r t τ L Y = (ρ τ • L) Y + (ρ τ • ρ hedge • z.rowSum r t) Y := by
  rw [tickFee,Loss.scale_add_loss,Loss.add_apply]

variable {z}

namespace Recital

variable (n : z.Recital g r t X)
include n

theorem venue_at : z.Venue g (fun _ => X) :=
  let ⟨_,p,m,b⟩ := n.fits.bound
  ⟨⟨by rtrop [n.zone],by rw [mass_Z]; rtrop, ⟨_,p,m,fun _ => b⟩,z.sounds_comm⟩,
   fun _ => n.gentle⟩

theorem tick_at (a : TickSpan g τ) (l : Loss.Mute z.sounds L) :
    z.Recital g r t ((z.tickFee r t τ L).prox .unary (fun _ => X)) := by
  refine n.venue_at.recital n.zone n.clock ?_ .unary
  have j := (z.j_exposes r t).up n.zone.1
  exact ((j.scale_right (by rtrop [n.zone])).trans
    (l.inr ((z.mute_dense _).smul (ρ hedge))).exposed).scale_right (by rtrop [n.zone])

theorem knock (a : TickSpan g τ) :
    z.Recital g r t (z.harp.knock r t x τ X) :=
  n.tick_at a (z.mute_dense _)

/-- Substitute arbitrary equivalent query cost in the knock objective. -/
theorem tick_transfer (a : TickSpan g τ)
    (l : Loss.Mute z.sounds L)
    (matchAx : ∀ {Z}, z.Recital g r t Z → (L Z).val =ₐ[g.v] (z.rowAx r t x Z).val) :
    Loss.Chooses g (z.tickFee r t τ L) .unary (fun _ => X) (z.harp.knock r t x τ X) := by
  have h {Z} (u : z.Recital g r t Z) :
      z.tickFee r t τ L Z =ₐ[g.v] z.tickFee r t τ (z.rowAx r t x) Z := by
    rw [z.tick_apply n.zone a,z.tick_apply n.zone a]
    xrtrop only [matchAx u,n.zone,a]
  exact Loss.chooses_prox.transfer (h (n.knock a)).le (h (n.tick_at a l)).symm.le

theorem tick_points (a : TickSpan g τ)
    (s : Points z.E g r t v q x) (p : Priced T) :
    Loss.Chooses g (z.tickFee r t τ (z.rowQuery r v T q))
      .unary (fun _ => X) (z.harp.knock r t x τ X) :=
  n.tick_transfer a (z.mute_query p) (fun u => u.points s p)

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
