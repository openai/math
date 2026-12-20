/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Draft
import OAI.Algebra.Order.MultiplicationBounds

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq Param Filter Ballet St

namespace Cab

variable {F : Cab z} {ε : ℝˢ} (f : F.Flight ε)
variable (q : Strip) (d : Recipe)
local notation "g" => z.main.G
local notation "ι" => z.main.G.ofReal
local notation "δ" => q.δ d
local notation "s" => q.slot ε
local notation "T" => tempo d ε


section
omit [PlaceAPI]

def wingK := 4 * Real.exp 2

lemma wingK_ok : 2 ≤ wingK := by
  unfold wingK; linarith [Real.add_one_le_exp 2]

lemma tail_room {r} (p : 0 ≤ r) (w : r ≤ 1) {u v} (k : |u-v| ≤ 1) {c : ℝ} (h : 0 < c) :
    Normal.tail (Real.sqrt 2 * |r * (δ*u) - r * (δ*v)|) (-(δ * c)) ≤
      δ * (wingK / (1+c)^2) := by
  have e := q.δ_pos d
  rw [← mul_sub,← mul_sub,mul_left_comm r,abs_mul,abs_of_pos e,mul_left_comm,
    ← mul_neg,Normal.tail_scale _ _ e.le]
  gcongr
  refine (Normal.tail_exp ..).trans ?_
  rw [Real.exp_add]
  have t : (Real.sqrt 2 * |r*(u-v)|)^2 ≤ 2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    have : |r*(u-v)| ≤ 1 := by rw [abs_mul,abs_of_nonneg p]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right w (abs_nonneg _) k
    linarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
  have b : Real.exp (-c) ≤ 4/(1+c)^2 := by
    rw [Real.exp_neg,show Real.exp c = Real.exp (c/2)^2 by
      rw [sq,← Real.exp_add,add_halves]]
    have g₀ := Real.add_one_le_exp (c/2)
    rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    nlinarith
  unfold wingK
  rw [mul_div_right_comm]
  exact mul_le_mul b (Real.exp_le_exp.mpr t) (by positivity) (by positivity)

end

include f

lemma Flight.sector_tail (a : wing.Arc) {u v} (j : |u-v| ≤ 1) {c} (h : 0 < c) :
    Capped (((F.move ((s).sector a) (T * std u) y₀).ntail
        (F.move ((s).sector a) (T * std v) y₀)
        (z.main.G.res (std (-(δ*c))*ε))).val / ε)
      (δ * (wingK / (1+c)^2)) := by
  let r := q.vaneFactor a
  have b : 0 ≤ r ∧ r ≤ 1 := q.vane_bound a
  have k : HasSt r (sts r) := has_sts (by trop only [b])
  have pos : 0 ≤ sts r ∧ sts r ≤ 1 := by
    shadow_part ℝˢ [k]; trop only [b]
  have rwrt (w) :
      F.move ((s).sector a) (T*w) y₀ =
        F.dart ((s).sector a) (r * (std δ * w) * ε) := by
    rw [dart,mul_comm _ ε]
    unfold r
    rw [←q.tempo_bias d, Strip.bias, ← q.arc_freq (ε:=ε), div_mul_cancel₀]
    have hz := ((s).sector a).a_pos
    standardize with hz
    exact (Real.sqrt_pos.mpr hz).ne'
  rw [rwrt,rwrt]
  have t := f.tone.dart_tail (f.pace.rib q a)
    (k.mul ((HasSt.of_std δ).mul (.of_std u)))
    (k.mul ((HasSt.of_std δ).mul (.of_std v))) (.of_std (-(δ*c)))
  exact (Capped.st t).mono (tail_room q d pos.1 pos.2 j h)

lemma Flight.max_tail (u v : ℝˢ) {t : (g).R} (m : gS.Mod t) :
    ∃ a : wing.Arc,
      let r (slot : Slot) := (F.move slot u y₀).ntail (F.move slot v y₀) t
      r (s) ≤ₐ[z.main.G.res gS.v] r ((s).sector a) := by
  let r (slot : Slot) := (F.move slot u y₀).ntail (F.move slot v y₀) t
  have : Nonempty (HFin wing.n) := wing_nonempty
  have k : Legal (fun a : HFin wing.n => r ((s).sector a)^2) := by unfold r; legal
  have p : r (s)^2 =ₐ[z.main.G.res gS.v] ravg (fun a : HFin wing.n => r ((s).sector a)^2) :=
    (F.project_move (ns_std _) u).tail_sq (F.project_move (ns_std _) v)
      (by trop only [f.pace.site q]) (by trop only [wing_n]) t m
  obtain ⟨a,h⟩ := exists_high k
  refine ⟨a,?_⟩
  have e := p.le.trans (AlmostLE.of_le h)
  rw [AlmostLE,sq_sub_sq] at e
  change r (s) ≤ₐ[_] r ((s).sector a)
  trop only [e,show 0 ≤ r ((s).sector a) from Flag.ntail_nonneg ..]

omit f [PlaceAPI] in
private lemma cap_down {G : Scale} (gg : gS ≤ G)
    {x y : G.R} {r : ℝ} (p : Pace ε)
    (h : x ≤ₐ[G.res gS.v] y) (b : Capped (y.val / ε) r) :
    Capped (G.res ε⁻¹ * x) r := by
  have m : G.Mod y.val := y.mod
  rw [div_eq_mul_inv,mul_comm] at b
  have c : Capped (G.res ε⁻¹ * y) r := by
    rw [← Scale.res_val y,← Scale.res_mul (by trop) m]
    unfold Capped at b ⊢
    rtrop
  exact c.down (by
    have t := h.mul_left_nonneg (show 0 ≤ G.res ε⁻¹ by rtrop) (by rtrop)
    rtrop)

lemma Flight.tail {u v} (j : |u-v| ≤ 1) {c} (h : 0 < c) :
    Capped ((F.lead q d ε (y 0) (std u)).ntail
      (F.lead q d ε (y 0) (std v)) (ι (-(δ*c)))) (δ * (wingK / (1+c)^2)) := by
  let t := z.main.G.res (std (-(δ*c))*ε)
  have e : ι (-(δ*c)) = z.main.G.res ε⁻¹ * t := by
    unfold t
    rw [← Scale.res_mul (by trop only [f.pace]) (by trop only [f.pace]),
      mul_comm (std _) ε,inv_mul_cancel_left₀ f.pace.1.ne',Scale.res_std]
  obtain ⟨a,k⟩ := f.max_tail q (T * std u) (T * std v)
    (t:=t) (by unfold t; rtrop only [f.pace])
  rw [e,lead,lead,F.run_scalar f.pace.eps,F.run_scalar f.pace.eps,
    Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,
    Arena.Pt.tail_smul _ _ _ (by rtrop only [f.pace])]
  exact cap_down (by trop only) f.pace k (f.sector_tail q d a j h)

theorem Flight.angle (G : Gear z.rankR) {K : ℝ} (k : wingK ≤ K) :
    (F.dance G d q ε).Angle K where
  line := by
    obtain ⟨A,p,b,t⟩ := f.lead_line q d
    exact ⟨A,p,b.trans (wingK_ok.trans k),t⟩
  tail u c hu hc := by
    have v : |u| ≤ 1 := by rcases hu with h|h <;> rw [h] <;> norm_num
    have a := f.tail q d (show |u-0| ≤ 1 by simpa) hc
    have b := f.tail q d (show |0-u| ≤ 1 by simpa) hc
    rw [show std (0:ℝ) = 0 by standardize; rfl] at a b
    have w : δ * (wingK / (1+c)^2) ≤ δ * (K / (1+c)^2) := by
      have := q.δ_pos d
      gcongr
    exact ⟨a.mono w,b.mono w⟩
  lipschitz _ _ mu mv := f.lead_lip q d (still_east z.rankR_pos G) mu mv (wingK_ok.trans k)
  switch j _ := (f.lead_increment q d still_y (still_east z.rankR_pos G)
    (u:=(j:ℝˢ)) (by rw [show (j:ℝˢ)=std (j:ℝ) by standardize; rfl]; trop only)).mono
    (mul_le_mul_of_nonneg_right (wingK_ok.trans k) (sq_nonneg _))
