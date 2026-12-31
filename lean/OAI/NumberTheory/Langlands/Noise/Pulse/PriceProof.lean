module

public import OAI.NumberTheory.Langlands.Noise.Price
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
import OAI.NumberTheory.Langlands.Noise.Pulse.Estimates
import OAI.Tactic.Langlands.Rapid.Gen.Rapid
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.NumberTheory.Langlands.EN.PhysicalBasic
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-! # Price estimates from thermal profiles -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Pulse

open ArithmeticGeometry.Langlands Probability.Langlands SetTheory.Langlands

open EN Lab _root_.Filter Real

private def err (k : ℕ) := (k : ℝ) ^ (-0.005 : ℝ)

private def residual (C : ℝ) (k : ℕ) :=
  (1+loss k)*(C*(exp (-log k)*3)) + 2*(loss k * log k + tiny k)

@[mk_iff]
private structure Ready (δ C : ℝ) (k : ℕ) : Prop where
  log : 1 ≤ log k
  size : 5 ≤ (k : ℝ) ^ (0.87 : ℝ)
  window : 3 * Real.log k ≤ (k : ℝ) ^ (0.87 : ℝ)
  bound : (exp (6*Real.log k)+1)*5^2 ≤ bound k
  absorb : (loss k*(5+2*Real.log k) + 2*tiny k)*(1+2*Real.log k) ≤ err k
  small : exp (-Real.log k)*3 ≤ δ
  tail : (residual C k)^2*2 ≤ err k
  err : err k ≤ 1

private theorem eventually_ready {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C) :
    ∀ᶠ k in atTop, Ready δ C k := by
  simp only [ready_iff, eventually_and, bound, err, residual, loss, tiny]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> eventual_growth

private theorem tail_arith {v r d ε s t : ℝ} (hs : 1 ≤ t) (hs' : 2*t < s)
    (hd : 0 ≤ d) (h : d ≤ v*r) (hr : r^2*2 ≤ ε) :
    d^2 / (2*(s-t)) ≤ v^2*(ε / (1+s)) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  calc
    _ ≤ (v*r)^2 * (2*(2*(s-t))) := by gcongr <;> linarith
    _ = v^2*(r^2*2) * (2*(s-t)) := by ring
    _ ≤ _ := by gcongr; linarith

private structure Armed (k : ℕ) where
  δ : ℝ
  C : ℝ
  C0 : 0 ≤ C
  distBound (t : ℝ) (z : ℂ) : exp (-t) * ‖z‖ ≤ δ →
    dist (joint t) (Cov.lower (cell z) • joint t) ≤ C * (exp (-t) * ‖z‖)
  ready : Ready δ C k

private theorem eventually_armed : ∀ᶠ k in atTop, Nonempty (Armed k) := by
  obtain ⟨δ,hd,C,hc,H⟩ := dist_joint_bound
  filter_upwards [eventually_ready hd hc] with k hk
  exact ⟨⟨δ,C,hc,H,hk⟩⟩

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {P : Palette S k D}
  {G : Geo finiteKit} {i j : ℕ}

local notation "V" => speed G K k

private theorem pulse (H : Armed k) (hP : P.Good 2) (hG : Physical G)
    (hi : Level k i) (hj : Level k j)
    {z f} (hf : P.Arrow i j z f) (hz : ‖z‖ ≤ 3)
    {a s : ℝ} (ha : 0 ≤ a) (ha' : a ≤ log k) (hs : 0 ≤ s) :
    fee (signal f) (P.scalar G i (-a)) (warm (P.scalar G j 0) (-s)) ≤
      V^2 * (exp (-2*(s+a)) * ‖z‖^2/2 + err k / (1+s)) := by
  have win := fun (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 2*log k) =>
    estimates hP hG hi hj hs ha ((by linarith : s+a ≤ 3*log k).trans H.ready.window)
      H.ready.size (le_trans (by gcongr (exp ?_ + 1)*_; linarith) H.ready.bound) hf hz
  have hl := loss_nonneg k
  have ht := tiny_pos k
  have hv : 0 ≤ V := sqrt_nonneg _
  rcases le_or_gt s (2*log k) with h|h
  · apply (win s hs h).1.trans
    refine mul_le_mul_of_nonneg_left (add_le_add (reg_le ..) ?_) (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ H.ready.absorb
    gcongr
  · have := hG.cone
    have hk := H.ready.log
    let x := P.scalar G i (-a)
    let y := warm (P.scalar G j 0) (-log k)
    rw [show -s = -log k + -(s - log k) by ring, ← warm_warm]
    apply (fee_cool (signal f) x y (fun _ => rfl) (by linarith)).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
    refine tail_arith hk h dist_nonneg ?_ H.ready.tail
    apply (win (log k) (by linarith) (by linarith)).2.trans
    apply mul_le_mul_of_nonneg_left _ hv
    have e : exp (-(log k+a))*‖z‖ ≤ exp (-log k)*3 := by gcongr; linarith
    have ed := (H.distBound _ _ (e.trans H.ready.small)).trans
      (mul_le_mul_of_nonneg_left e H.C0)
    unfold residual
    exact add_le_add_left (mul_le_mul_of_nonneg_left ed (by positivity)) _

private lemma smallEntropy {α β : Type} [Finite α] [Nonempty α]
    {N : ℕ} {f : α → β} (h : Few N f) : (FinLaw.unif α).entropy f ≤ log N := by
  refine (FinLaw.shannon_le_log_support _).trans (Real.log_le_log
    (Nat.cast_pos.mpr (Finset.card_pos.mpr (FinLaw.support_nonempty _)))
    (Nat.cast_le.mpr ?_))
  refine le_trans ?_ h.ncard_le
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun y hy => (FinLaw.mem_support_map_unif f y).mp hy) h.finite

local notation "W" => Word K k
local notation "L" => ofFinite W

private def piece (f : W → W) : Piece (Lab.prod L L) L :=
  (Piece.snd L L).pull (signal f)

private theorem fee_eq (f : W → W) (x y : State G L) :
    fee (signal f) x y = lon y - pairing (tag G (piece f)) (x ⊗ₑ y) := by
  rw [fee, piece, tag_pull, tag_snd, pairing_comm, ← pairing_push (signal f).symm,
    push_symm_push]

private theorem predict [PredictionResults] [IsCone G]
    {w} (hw : HasRate G w) {N : ℕ} {f g : W → W} (h : Few N (fun x => g x - f x)) :
    dist (tag G (piece f)) (tag G (piece g))^2 ≤ 4*w*log N := by
  let : AddCommGroup L := inferInstanceAs (AddCommGroup W)
  have h' : Few N (fun x => piece g x - piece f x) := by
    refine (h.comp (fun x => x.1)).congr ?_
    intro x
    change _ = (x.2 + g x.1) - (x.2 + f x.1)
    abel
  have hp := predict_tag hw (piece f) (piece g) id
  rw [pairing, hw.dist_tag_zero_sq, hw.dist_tag_zero_sq] at hp
  simp only [id_eq] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left (smallEntropy h') hw.nonneg]

private theorem pay_arith {d w A M v : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ M)
    (hv : v^2 = w * M) (hd : d^2 ≤ 4*w*A) :
    d * (2*(v*M)) ≤ v^2 * (4 * √(M*A)) := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = d^2 * (2*(v*M))^2 := by ring
    _ ≤ 4*w*A * (2*(v*M))^2 := by gcongr
    _ = _ := by
      rw [mul_pow (v^2), mul_pow 4, sq_sqrt (by positivity)]
      linear_combination -16*v^2*A*M * hv

private theorem pay [PredictionResults] (hG : Physical G)
    {N : ℕ} {f g : W → W} (h : Few N (fun x => g x - f x))
    {A : ℝ} (ha : 0 ≤ A) (ha' : log N ≤ A) (x y : State G L)
    (hx : dist x 0 ≤ V * mass K k) (hy : dist y 0 ≤ V * mass K k) :
    fee (signal f) x y - fee (signal g) x y ≤ V^2 * (4 * √(mass K k * A)) := by
  have := hG.cone
  obtain ⟨w,hw⟩ := hG.hasRate
  rw [fee_eq, fee_eq, sub_sub_sub_cancel_left]
  apply ((le_abs_self _).trans (abs_pairing_sub_le ..)).trans
  rw [dist_comm (tag ..)]
  have hv : V^2 = w * mass K k := by
    rw [speed, sq_sqrt (rate_nonneg ..), hw]
    rfl
  refine le_trans ?_ (pay_arith ha (mass_nonneg ..) hv
    ((predict hw h).trans (mul_le_mul_of_nonneg_left ha'
      (mul_nonneg (by norm_num) hw.nonneg))))
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  rw [two_mul, ← zero_tens_zero]
  apply (dist_triangle _ (0 ⊗ₑ y) _).trans
  rw [dist_tens_tens_right, dist_tens_tens_left]
  exact add_le_add hx hy

private theorem scalar_bound (hP : P.Good 2) (hG : Physical G) (i) :
    dist (P.scalar G i 0) 0 ≤ V * mass K k := by
  rw [Palette.scalar, dist_push_zero]
  exact (hP.dist_zero hG _ _).trans (by simp)

private theorem good [PredictionResults] (H : Armed k)
    (hs : 6 + 4*√(mass K k * (Module.finrank ℚ E * (k:ℝ)^(0.03:ℝ))) ≤
      (k:ℝ)^(0.55:ℝ))
    (hP : P.Good 2) : P.GoodFee := by
  constructor
  · intro G hG i j hi hj z f hf hz a s ha ha' hs
    exact pulse H hP hG hi hj hf hz ha ha' hs
  · intro G hG i j hi hj hij a ha ha' c hc hz
    have hf := pulse H hP hG hi hj (.corr hij ha hc) hz
      (le_refl 0) (le_trans (by norm_num) H.ready.log) (le_refl 0)
    rw [neg_zero, warm_zero, add_zero, mul_zero, exp_zero, one_mul, add_zero, div_one] at hf
    have hf' : ‖S.σ c‖^2 / 2 + err k ≤ 6 := by
      have : ‖S.σ c‖^2 ≤ 3^2 := by gcongr
      linarith only [this, H.ready.err]
    have hn : log (↑(a ^ Module.finrank ℚ E) : ℝ) ≤
        Module.finrank ℚ E * (k:ℝ)^(0.03:ℝ) := by
      rw [Nat.cast_pow, log_pow]
      exact mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity) ha').trans_eq (log_exp _)) (by positivity)
    have hp := pay hG (hP.corr_coeff hij hj ha hc) (by positivity) hn _ _
      (scalar_bound hP hG i) (scalar_bound hP hG j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    rw [mul_add]
    exact (sub_le_iff_le_add'.mp hp).trans
      (add_le_add (hf.trans (mul_le_mul_of_nonneg_left hf' (sq_nonneg _))) le_rfl)

private theorem mass_eq (k : ℕ) : mass K k = k * mass K 1 := by
  simp only [mass, Nat.card_eq_fintype_card, Word.card, Nat.cast_pow, log_pow, Nat.cast_mul,
    one_mul, mul_assoc]

public theorem prices [PredictionResults] [Thermal] :
    ScalarPrices := by
  constructor
  intro E K _ _ _ _ _ S
  have h : ∀ᶠ k : ℕ in atTop,
      6 + 4*√((k:ℝ)*mass K 1 * (Module.finrank ℚ E * (k:ℝ)^(0.03:ℝ))) ≤
      (k:ℝ)^(0.55:ℝ) := by
    have := mass_nonneg K 1
    eventual_growth
  filter_upwards [h, eventually_armed, eventually_good S 2] with k hs ⟨H⟩ hP D hd
  exact good H (by rwa [mass_eq]) (hP D hd)

end OAI.NumberTheory.Langlands.Noise.Pulse
