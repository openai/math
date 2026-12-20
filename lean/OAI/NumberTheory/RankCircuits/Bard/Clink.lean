module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Tick
public import OAI.NumberTheory.RankCircuits.Freeze.Click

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

variable {z}

theorem StageRow.pulse (s : z.StageRow r t X) (i) :
    z.harp.pulse r t i X = z.harp.knock r t (hsingle (markCol i) 1) pulseTime X := by
  let x := hsingle (markCol i) (1 : ℝˢ)
  let N := z.tickFee r t pulseTime (z.rowAx r t x)
  let Y := N.prox .unary (fun _ => X)
  let B := ρ pulseTime • z.penLoss r
  have py : z.penLoss r Y = 0 :=
    le_antisymm ((z.drains_knock _).trans s.pen.le) (Loss.nonneg ..)
  have b : B Y = 0 := by unfold B; rw [Loss.smul_apply,py,mul_zero]
  have e : z.harp.cost (.pulse r t i) = N+B := by
    rw [cost_pulse,dense,Harp.flash,band_add,band_add,band_scale,Loss.scale_add_loss]
  rw [Instrument.pulse,e]
  apply Loss.prox_eq
  generalize (N+B).prox .. = Z
  change (N+B) Y + _ ≤ _
  rw [Loss.add_apply,b,add_zero,Loss.add_apply]
  exact (N.prox_le _ _ Z).trans (by cash [B.nonneg Z])

theorem Recital.knock_almost (n : z.Recital g r t X) (a : TickSpan g τ) (tinyτ : τ ≤ Q 800)
    (b : (z.rowSum r t X).val ≤ Q 800)
    (s : Points z.E g r t v q x) (p : Priced T) :
    Freeze.Almost Igneous.W (ρ τ • z.rowQuery r v T q) X (z.harp.knock r t x τ X) := by
  let B := ρ τ • ρ hedge • z.rowSum r t
  let M := ρ τ • z.rowQuery r v T q
  let Y := M.prox .unary (fun _ => X)
  have by' : B Y =ₐ[Igneous.W] 0 := by
    have d : z.rowSum r t Y ≤ z.rowSum r t X :=
      z.drains ((z.mute_query p).smul _) _
    unfold B; rw [Loss.smul_apply,Loss.smul_apply]
    rtrop only [a,n.zone,tinyτ,b,d,(z.rowSum r t).nonneg Y]
  have h := n.tick_points a s p Y
  rw [tick_split,tick_split] at h
  change M _ + B _ + _ ≤ₐ[g.v] M _ + B _ + _ at h
  intro Z
  have k : M Y + fid .unary (fun _ => X) Y ≤ M Z + fid .unary (fun _ => X) Z :=
    M.prox_le ..
  rw [fid_diag,fid_diag] at h k
  rw [X.d_comm,X.d_comm Z]
  change M _ + _ ≤ₐ[Igneous.W] M _ + _
  xrtrop only [h,k,n.zone,by',B.nonneg (z.harp.knock r t x τ X)]

variable (z)

theorem clinks : Freeze.Click z := by
  intro k f c r t X _ fired has a _ v T q s p
  have n := Fired.stageRow fired ((Tag.has_burn ..).mpr has)
  have m := n.plays (show Zone (QS 1400) by trop)
  have d : TickSpan (QS 1400) Zoom.delta := by trop
  have b : (z.rowSum r t X).val ≤ Q 800 := by
    change z.harp.rateAt r t X ≤ _
    trop only [a.rate]
  dsimp only
  refine ⟨?_,m.knock_almost d (by trop) b s p,?_⟩
  · refine Growth.AlmostEq.trans ?_ a.pitch
    change (z.rowQuery r v T q _).val =ₐ[2]
      (z.rowAx r t (lash k) (z.harp.knock r t (lash k) Zoom.delta X)).val
    unfold touch
    trop only [(m.knock (x:=lash k) d).points s p]
  rw [n.pulse]
  exact m.knock_almost (by trop) (by trop) b s p

end Archive
end OAI.NumberTheory.RankCircuits
