module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Tick
public import OAI.NumberTheory.RankCircuits.Harp.Tempo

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

namespace Recital

variable {z}

-- Compare optimum using a small addition to force the row into play.
private theorem plus_floor (n : z.Recital g r t X)
    (l : Loss.Mute z.sounds L) {e : topS.R} (f : Loss.Fat g e)
    {c : ℝˢ}
    (h : ∀ {Y}, z.Recital g r t Y →
      c ≤ₐ[g.v] (L Y).val + (X.d Y).val^2/2) :
    c ≤ₐ[g.v] (L Y).val + (X.d Y).val^2/2 + e.val * (z.rowSum r t X).val := by
  let B := e • z.rowSum r t
  let U := (L+B).prox .unary (fun _ => X)
  let V := L.prox .unary (fun _ => X)
  have j := (z.j_exposes r t).up n.zone.1
  have u : z.Recital g r t U :=
    n.venue_at.recital n.zone n.clock
      ((j.scale_right f).trans (l.inr ((z.mute_dense _).smul _)).exposed) .unary
  have a := (L+B).prox_le .unary (fun _ => X) V
  have b := L.prox_le .unary (fun _ => X) Y
  rw [fid_diag,fid_diag] at a b
  change (L+B) U + U.d X ^ 2/2 ≤ _ at a
  change L V + V.d X ^ 2/2 ≤ _ at b
  rw [Loss.add_apply,Loss.add_apply,U.d_comm X] at a
  rw [Y.d_comm X] at b
  have d : z.rowSum r t V ≤ z.rowSum r t X := z.drains l _
  have m : B V ≤ e * z.rowSum r t X := by
    unfold B; rw [Loss.smul_apply,max_eq_left f.pos.le]
    gcongr
    · exact f.pos.le
  xrtrop only [a,b,B.nonneg U,m,n.zone,h u]

theorem uniform_floor (n : z.Recital g r t X) (hx : g.Mod (hvnorm x)) :
    ∃ C : ℝˢ, 0 ≤ C ∧ g.Mod C ∧
    ∀ {v T q}, Points z.E g r t v q x → Priced T →
    ∀ {j : ℝˢ}, TickSpan g j → ∀ Y,
      (z.rowAx r t x X).val ≤ₐ[g.v] (z.rowQuery r v T q Y).val + j*(X.d Y).val^2/2 + C/j := by
  obtain ⟨k,_,m,h⟩ := (n.responsive_ax hx).slope
  refine ⟨k.val^2/2 + (z.rowSum r t X).val, by rtrop [(z.rowSum r t).nonneg X],
    by rtrop [n.costs_sum.mod], ?_⟩
  intro v T q s p j a Y
  let b := ρ j⁻¹
  have bj : b.val =ₐ[g.v] j⁻¹ := by unfold b; rtrop [n.zone]
  have mb : Loss.Fat g b := by rtrop
  have sw (X) :
      ((b • z.rowQuery r v T q) X).val = b.val * (z.rowQuery r v T q X).val := by
    rw [Loss.smul_apply,max_eq_left mb.pos.le,Scale.R.val_mul]
  let A := (z.rowAx r t x X).val
  have lo {U} (u : z.Recital g r t U) :
      b.val*A - b.val^2*k.val^2/2 ≤ₐ[g.v]
      ((b • z.rowQuery r v T q) U).val + (X.d U).val^2/2 := by
    rw [sw]
    unfold A
    xrtrop only [h U,mb,n.zone,u.points s p,sq_nonneg ((X.d U).val-b.val*k.val)]
  have d := n.plus_floor (Y:=Y) ((z.mute_query p).smul b)
    (e:=b^2) (by rtrop) lo
  rw [sw] at d
  have g₁ : b.val*(A - (z.rowQuery r v T q Y).val -
      b.val*(k.val^2/2 + (z.rowSum r t X).val)) ≤ₐ[g.v] (X.d Y).val^2/2 := by
    xrtrop only [d,n.zone]
  have g₂ : A - (z.rowQuery r v T q Y).val -
      b.val*(k.val^2/2 + (z.rowSum r t X).val)
      ≤ₐ[g.v] b.val⁻¹*((X.d Y).val^2/2) := by
    xrtrop only [g₁,mb,bj,a]
  unfold A b at g₂
  xrtrop only [g₂,a,n.zone]

-- competitor U even if actual low retention is only achieved at a nearby W.
private theorem mist {W U : z.Z.Pt} (near : W.Near g U)
    (m : g.Mod (z.rowSum r t W).val) (p : Priced T) :
    ∃ Z, W.Near g Z ∧
      (z.rowSum r t Z).val ≤ₐ[g.v] (z.rowSum r t W).val ∧
      z.rowQuery r v T q Z ≤ z.rowQuery r v T q U := by
  by_cases e : W.d U = 0
  · obtain rfl := (Pt.d_eq_zero ..).mp e
    exact ⟨_,near,by rtrop,le_rfl⟩
  let M := W.d U • z.rowSum r t
  let Z := M.prox .unary (fun _ => U)
  have h : W.d U * z.rowSum r t Z + Z.d U ^ 2/2 ≤
      W.d U * z.rowSum r t W + W.d U ^ 2/2 := by
    have := M.prox_le .unary (fun _ => U) W
    simpa only [M,fid_diag, Loss.smul_apply,max_eq_left (W.d_nonneg U)] using this
  refine ⟨Z,near.trans (Pt.Near.symm ?_),?_,?_⟩
  · rtrop only [h,m,near,(z.rowSum r t).nonneg Z,W.d_nonneg U]
  · have d : z.rowSum r t Z ≤ z.rowSum r t W + W.d U/2 := by cash
    rtrop only [d,near]
  · simpa only [Weights.E_const] using
      z.mutual_prox (z.mute_query p) ((z.mute_dense _).smul _) .unary (fun _ => U)

theorem test_tick (n : z.Recital g r t X) (a : TickSpan g τ)
    (s : Points z.E g r t v q x) (p : Priced T)
    {P W U : z.Z.Pt} (hp : P = z.harp.knock r t x τ X)
    (near : W.Near g U)
    (wp : (z.rowSum r t W).val ≤ₐ[g.v] (z.rowSum r t P).val)
    (md : g.Mod (X.d W).val) (md' : g.Mod (P.d W).val) :
    τ * (z.rowAx r t x P).val + (X.d P).val^2/2 + (P.d W).val^2/2 ≤ₐ[g.v]
    τ * (z.rowQuery r v T q U).val + (X.d W).val^2/2 := by
  have hp' : z.Recital g r t P := hp ▸ n.knock a
  have mw : g.Mod (z.rowSum r t W).val := by
    rtrop only [wp,hp'.costs_sum.mod,(z.rowSum r t).nonneg W]
  obtain ⟨Z,hz,wz,qz⟩ := mist (q:=q) (v:=v) near mw p
  have xw := (Pt.Near.refl _).d_sq hz md
  have pw := (Pt.Near.refl _).d_sq hz md'
  have c : Loss.Chooses g (z.tickFee r t τ (z.rowQuery r v T q)) .unary (fun _ => X) P :=
    hp ▸ n.tick_points a s p
  have b := c.gap (Y:=Z) (by rtrop only [pw,md'])
  rw [fid_diag,fid_diag,z.tick_apply n.zone a,z.tick_apply n.zone a,P.d_comm X,Z.d_comm X] at b
  xrtrop only [n.zone,a,b,xw,pw,wz.trans wp,qz,hp'.points s p,
    (ρ τ).val * (ρ hedge).val]

end Recital

end Archive
end OAI.NumberTheory.RankCircuits
