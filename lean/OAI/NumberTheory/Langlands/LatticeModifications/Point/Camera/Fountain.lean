module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Tube

/-!
# Camera revenue from shallow film clips

Mask a straight bar. The resulting rank function of width is convex.
So a coupon secant seen through arbitrarily shallow widths
(at fixed Camera! chosen even before arithmetic transfer)
controls average slope through every positive width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

section

variable {C : Ac.{0}} [GenericSeed.{0}] [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X : FB C} (a : Camera X) (x : Sb (gen _ X))

def slopeBar (d : ℝ) := rk (a.push d (genRed d x))

lemma readBar {W d : ℝ} (h : d ≤ W) :
    rk (a.push W (genTail W d x)) = a.slopeBar x d := by
  unfold push
  rw [genTail_of_le h, ← Mor.seq_push, up_nat,Mor.seq_push]
  exact (len _).sb_push_monic (monic_up ..) _

lemma lowerBar {W d t : ℝ} (h : d ≤ W) (ht : 0 ≤ t) :
    (tau t _).push (a.push W (genTail W d x)) =
      a.push W (genTail W (d-t) x) := by
  unfold push
  rw [← lower_genTail h ht, ← Mor.seq_push, ← Mor.seq_push, tau_nat]

omit [GenericSeed] [TauDepth C] [LengthComplete C] in
private theorem gb {X : C} (y : Sb X) : gap y ⊥ = rk y := by
  rw [gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero]

lemma belowBar {W d t : ℝ} (h : d < W) (ht : 0 < t) :
    (a.slopeBar x d - a.slopeBar x (d-t)) / t * (W-d) ≤ a.slopeBar x W := by
  let : Lowers (Sb (win W a.stage)) := {
    lower t := (tau t _).push
    lower_le _ _ := push_tau_le ..
    lower_nonpos e _ := by rw [tau_nonpos e,Mor.aid_push]
    lower_sup _ _ _ := Mor.push_sup ..
    lower_add {s t} hs ht _ := by rw [add_comm s t, tau_add ht hs, Mor.seq_push]
    gap_lower_le _ _ _ := Mor.gap_push ..
  }
  let g (r) := a.push W (genTail W r x)
  have m := sub_pos.mpr h
  have l : lower (W-d) (g W) = g d := by
    have q := a.lowerBar x (W := W) le_rfl m.le
    rw [sub_sub_cancel] at q
    exact q
  rw [← a.readBar x le_rfl (W := W),← gb]
  apply le_trans _ (clip_le (g W) _ (W-d))
  rw [← le_div_iff₀ m,div_le_iff₀ ht,mul_comm _ t]
  apply le_trans _ (TailLE_of_lower (g W) ⊥ m t ht)
  have e : lower t (g d) = g (d-t) := a.lowerBar x h.le ht.le
  rw [l,clip,e, gb,gb]
  unfold g
  rw [a.readBar x h.le,a.readBar x ((sub_le_self _ ht.le).trans h.le)]

end

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [GenericSeed.{0}]
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : ∀ i, FB (C i)} [Serre.Available.{0}]
  (S : Sound U) (W : I → ℝ)
  (x : ∀ i, Sb (gen _ (X i))) (a : ∀ i, Camera (X i))

abbrev feed (i) := (win (W i)).map (a i).mask

abbrev tint (d) := S.printPic (feed W a) (S.tube W x d)

lemma tintClip {r} (hr : S.Rate x r) (hS : ∀ i, S.width i = 1)
    {d t} (hw : ∀ᶠ i in U.f, d ≤ W i) (ht : 0 < t) :
    Tendsto (fun i => ((a i).slopeBar (x i) d - (a i).slopeBar (x i) (d-t)) /
        S.unit i)
      U.f (𝓝 (clip (tint S W x a d) ⊥ t)) := by
  have h := (hr.shows W d).push (feed W a)
  refine ((h.gap S.shows_bot).sub ((h.lower t).gap S.shows_bot)).congr' ?_
  filter_upwards [hw] with i hi
  dsimp only [Pi.bot_apply]
  rw [gb,gb,← sub_div,Sound.tubeRaw,Sound.scale,hS,one_mul,one_mul,one_mul]
  rw [lowerBar _ _ hi ht.le,readBar _ _ hi,readBar _ _ ((sub_le_self _ ht.le).trans hi)]

lemma revenues {r} (hr : S.Rate x r) (hS : ∀ i, S.width i = 1)
    (hw : ∀ d, ∀ᶠ i in U.f, d ≤ W i)
    (price : ℝ) (h : ∀ b > 0, ∀ q < price, ∃ d ∈ Set.Ioo 0 b, ∃ t > 0,
      t*q < clip (tint S W x a d) ⊥ t)
    {b : ℝ} (hb : 0 < b) {ε} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ z ≥ b,
      z * ((price - ε)*S.unit i) ≤ rk ((a i).push z (genRed z (x i))) := by
  rcases le_or_gt (price-ε) 0 with l | l
  · exact .of_forall fun _ _ hz => (mul_nonpos_of_nonneg_of_nonpos (hb.trans_le hz).le
      (mul_nonpos_of_nonpos_of_nonneg l (S.unit_pos _).le)).trans (rk_nonneg _)
  let q := price - ε/2
  have q0 : 0 < q := by unfold q; linarith
  obtain ⟨d,hd,t,ht,k⟩ := h (min b (ε/2*b/q)) (by positivity) q
    (sub_lt_self _ (half_pos he))
  obtain ⟨db,de⟩ := lt_min_iff.mp hd.2
  filter_upwards [(tintClip S W x a hr hS (hw d) ht).eventually
    (le_mem_nhds k)] with i hi z hz
  have dz := db.trans_le hz
  rw [le_div_iff₀ (S.unit_pos i),mul_assoc] at hi
  rw [mul_comm t,← le_div_iff₀ ht] at hi
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr dz.le)).trans
    ((a i).belowBar (x i) dz ht))
  rw [← mul_assoc,mul_comm _ (z-d),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (S.unit_pos i).le
  have j := ((lt_div_iff₀ q0).mp de).le.trans
    (mul_le_mul_of_nonneg_left hz (half_pos he).le)
  unfold q at *
  linarith
