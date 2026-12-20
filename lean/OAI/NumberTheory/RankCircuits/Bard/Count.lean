module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Wheel
public import OAI.NumberTheory.RankCircuits.Carillon.Tally

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync MatTrop

variable {z} {r : Row} {t τ : ℝˢ} {x y : Vec} {F P X Y : z.Z.Pt}
local notation "g" => gS.v
local notation "ℰ" => z.harp.pitchAt r t
local notation "J" => z.harp.rateAt r t

variable {k : ℕˢ} {i j : Marker}
local notation "ê" i:max => (hsingle (markCol i) 1 : Vec)

theorem rate_knock (knock : P = z.harp.knock r t x τ F) :
    J P ≤ J F := knock ▸ z.drains_knock _

variable (n : z.StringOn r t F) (d : Steady z.motionPlay k F)
  (hk : RetireOK k) (hi : i ∈ pool k) (a : TickSpan gS τ)
  (knock : P = z.harp.knock r t (ê i) τ F)
include n d hk hi a knock

theorem reverb_total :
    (m-k)*(ℰ (ê i) F - ℰ (ê i) P) ≤ₐ[g] 3*m*(J F - J P) := by
  have p := knock.symm ▸ n.knock (ê i) a
  -- tally as in sub_sparse
  have b := Instrument.chime_split_bound (pool k)
    (fun j => z.harp.chime r t P j - z.harp.chime r t F j) (by legal)
    ((ℰ (ê i) P - ℰ (ê i) F)/3) 0
    (fun j hj => by
      rw [Scale.R.val_sub]
      change ℰ (ê j) P - ℰ (ê j) F ≤ₐ[_] _
      trop -triggers only [reverb_live n d hi hj a knock])
    (fun j _ => by
      rw [Scale.R.val_sub]
      exact AlmostLE.of_le (sub_nonpos.mpr (pitch_knock knock (hsingle j 1))))
  rw [Scale.sum_sub (f:=z.harp.chime r t P) («g»:=z.harp.chime r t F) (by legal) (by legal),
    Scale.R.val_sub,hk.pool_card_cast,mul_zero] at b
  have u := p.recital.inTune.trace
  have v := n.recital.inTune.trace
  unfold Instrument.TraceTune at u v
  xtrop -triggers only [b,u,v]

theorem reverb_coarse :
    ℰ (ê i) F - ℰ (ê i) P ≤ₐ[g] 8*(J F - J P) := by
  have l : 0 < m ∧ gS.Mod m⁻¹ ∧ (k:ℝˢ) ≤ m/2 := by
    have h : (k:ℝˢ) ≤ Q 451 := hk
    trop only [h]
  xtrop -triggers only [reverb_total n d hk hi a knock,rate_knock knock,l,m-k]

theorem reverb_sharp (small : J F ≤ Q 150) :
    ℰ (ê i) F - ℰ (ê i) P ≤ₐ[Q 120] 3*(J F - J P) := by
  have h : (k:ℝˢ) ≤ Q 451 := hk
  have pos : (0:ℝˢ) ≤ k := by standardize; positivity
  xtrop only [h,pos,small,Instrument.rateAt_nonneg z.harp r t P,
    rate_knock knock,reverb_total n d hk hi a knock,
    (k:ℝˢ)*(J F - J P), m-k]

end Archive
end OAI.NumberTheory.RankCircuits
