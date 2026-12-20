/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.PriceStage
public import OAI.NumberTheory.RankCircuits.Harp.Power
public import OAI.NumberTheory.RankCircuits.Harp.Thermal
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {d : QPack z.E I B}
variable {w : ℝˢ} {D : topS.R} {k : Counts B} {n : ℕˢ}

def sparkFee (P : Pool z.E I) (X : z.Z.Pt) (w : ℝˢ)
    (d : QPack z.E I B) (k : Counts B) (n : ℕˢ)
    (q : FormVars B n) : topS.R :=
  z.plunk P (d (ifst q)) X *
    (z.width w (d (ifst q)) * tuning (share (k (ifst q)) (hval (isnd q))))

@[legal] lemma legal_sparkFee : Legal (z.sparkFee (I:=I) (B:=B)) := by unfold sparkFee; legal

variable {z}

namespace Credit

variable (c : z.Credit g P X w d k D) (p : BeatPrice g w)
include c p

theorem share_small (i : B) (b : ℕˢ) : alto.Mod (share (k i) b) := by
  have h : 0 ≤ (share (k i) b : ℝˢ) := by standardize; positivity
  trop only [share_cast_le (k i) b,h,c.count p i]

theorem share_mod (i : B) (b : ℕˢ) :
    g.Mod (z.width w (d i) * tuning (share (k i) b)).val := by
  have h : 0 ≤ (share (k i) b : ℝˢ) := by standardize; positivity
  have m := c.modest i
  rw [volumes_apply] at m
  rtrop only [h,m,share_cast_le (k i) b,p,c.count p i,(c.clear i).fine]

theorem width_nn (i) : 0 ≤ z.width w (d i) :=
  tuning_pos (by trop only [p,(c.clear i).fine])

theorem share_nn (i) (b) :
    0 ≤ z.width w (d i) * tuning (share (k i) b) :=
  mul_nonneg (c.width_nn p i) (tuning_pos (by standardize; positivity))

theorem noise_share (i) (b) (Y) :
    z.noise (P.line (d i) ^ share (k i) b) Y Y / topS.res w ≤
      z.plunk P (d i) Y * (z.width w (d i) * tuning (share (k i) b)) := by
  have t := c.share_small p i b
  apply (div_le_div_of_nonneg_right (z.noise_pow (c.clear i).vivid.soft (by trop) Y)
    (by rtrop only [p])).trans_eq
  rw [mul_div_assoc, ← z.plunk_width (c.clear i) p,tuning_eq t]
  ring

omit p in
theorem cheap : CheapBook (P.lines d) :=
  fun i => by rw [lines_apply]; exact (c.clear i).soft

theorem heat (s : z.Stage g X) (n : ℕˢ) :
    z.Heat g X (Arc.keys n k (P.lines d)) (topS.res w)
      (z.sparkFee P X w d k n) where
  scale := by trop
  gentle := s.gentle
  cheap := keys_cheap (c.count p) c.cheap n
  rate := by rtrop
  tiny := by rtrop
  legal_cost := by legal
  nonneg _ := mul_nonneg (Loss.nonneg ..) (c.share_nn p _ _)
  heat q _ lp r := by
    rw [keys_eq,lines_apply,sparkFee]
    intro Y
    have e := (c.play (ifst q)).core_le (by trop) s.fits lp r
    change z.plunk P _ Y ≤ₐ[g.v] _ at e
    xrtrop only [e,p,c.noise_share p (ifst q) (hval (isnd q)) Y,
      c.share_mod p (ifst q) (hval (isnd q)), c.share_nn p (ifst q) (hval (isnd q))]

theorem share_total [topS.Small (HFin n)] (i) (lt : k i < 2 ^ n) :
    Scale.sum (fun b : HFin n => tuning (share (k i) (hval b))) = topS.res (k i) := by
  simp only [tuning_eq (c.share_small p i _)]
  rw [Scale.sum_res (by legal) (fun b => by trop only [c.share_small p i (hval b)]), share_sum lt]

theorem sparkFee_total [topS.Small B] [topS.Small (HFin n)] (lt : ∀ i, k i < 2 ^ n) :
    Scale.sum (z.sparkFee P X w d k n) = z.yieldSum P X d (volumes w d k) := by
  rw [Scale.sum_prod (I:=B) (J:=HFin n) (by legal),yieldSum]
  congr 1; funext i
  simp [sparkFee,-volumes_apply]
  rw [Scale.sum_mul _ (by legal),Scale.sum_mul _ (by legal),
    c.share_total p i (lt i), c.amount p]
  ring

theorem exponent :
    ∃ n : ℕˢ, g.Mod n ∧ ∀ i, k i < 2 ^ n := by
  refine ⟨Qbits 1250001, by trop only [p], fun i => ?_⟩
  rw [← QN_pow_two]
  have h : (k i : ℝˢ) < (QN 1250001 : ℝˢ) := by trop only [c.count p i]
  standardize with h
  exact_mod_cast h

end Credit

end OAI.NumberTheory.RankCircuits.Archive
