module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.TransferSpec
import OAI.NumberTheory.Transcendence.Tensor.Dual.Packet
import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
import OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.Arith.Adelic.Often
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Proof of one-step transfer

Use high multiplicity both at the transfer step and at final
separation. Key: the error directions that arise at active embeddings
belong to a controlled packet up to adding a multiple of the base.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Real (exp)
open Arith Arith.Emb

variable {X : Type} {L : Layout Plane X} {B : ℝ} {n : ℕ}
    {f : (Fin n → X) → ℤ} {θ : ℝ}

lemma pow_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^r ≤ exp r := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_right this hr

lemma pow_neg_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^(-r) ≤ exp (-(r/2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right this hr]

lemma saving_vanish [Fintype X] {Y : X → ℤ}
    (hy : ∀ x, |(Y x : ℝ)| ≤ 1)
    {p q H δ Q D F : ℝ}
    (hyp : TP L (fun x => Y x) p)
    (hwidth : Width L.supp 100)
    (hn : 0 < n) (hB : 0 ≤ B)
    (hD : (Fintype.card X : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hsep : ∀ a b, Atom (TP L) (B+1) q a → Atom (TP L) (B+1) (p+100) b →
      PairVanishes f θ a b)
    (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hcost : D + F + 4 + H < (θ/2)*(Q/2*δ))
    {T : X → qbar} (hT : Saving L B p q H δ Q T) :
    PairVanishes f (θ/2) (fun x => (T x : ℂ)) (fun x => Y x) := by
  have packetY : (fun x => (Y x : ℂ)) ∈ packet L B p := by
    have h : Atom (TP L) B p (fun x => (Y x : qbar)) :=
      ⟨fun _ => isIntegral_algebraMap,
       fun σ i => by
         rw [map_intCast, Complex.norm_intCast]
         exact (hy i).trans (Real.one_le_rpow (by norm_num) hB),
       fun σ => by simpa [Function.comp_def]⟩
    simpa using h.mem_packet
  obtain ⟨P, hP, hm, hP₀, hact⟩ :=
    hT.close.alloc none qbar.val.toRingHom (div_nonneg hQ (show (0:ℝ) ≤ 2 by norm_num))
  suffices PairVanishes f (θ/2) T (fun x => Y x) by
    simpa [Function.comp_def] using this.map qbar.val.toRingHom
  have ft := Set.finite_range T
  apply PairVanishes.step (θ' := θ) hn hD hf (light_logsAff ft) hP hP₀
  · intro v i
    rw [norm_cHom]
    exact v.abv_le_exp_logsAff ft i
  · intro v i
    rw [norm_cHom]
    refine (v.abv_intCast_le (a := 0) (by simpa using hy i)).trans (Real.exp_le_exp.mpr ?_)
    simpa [arch] using v.logsAff_nonneg ft
  · rw [mean_logsAff ft, show θ-θ/2 = θ/2 by ring]
    exact (add_le_add le_rfl hT.height).trans_lt
      (hcost.trans_le <| mul_le_mul_of_nonneg_left hm (div_nonneg hθ (show (0:ℝ) ≤ 2 by norm_num)))
  intro v hv
  have hnlogs := v.logsAff_nonneg ft
  obtain ⟨eq, σ, ⟨U, hU, herr⟩, rfl⟩ := hact v hv
  rw [eq, cHom_galois]
  let V (x) := (σ (T x) : ℂ)
  refine ⟨V - U, fun x => ?_, ?_⟩
  · exact (herr x).trans <| (pow_neg_le_exp hQ).trans <| Real.exp_le_exp.mpr
      (by simpa using sub_le_sub hnlogs (show Q/2 ≤ Q/2 from le_rfl))
  let φ : qbar →+* ℂ := qbar.val.toRingHom.comp (σ : qbar →+* qbar)
  change ∀ t : ℂ, PairVanishes f θ (V - (V - U)) ((φ ∘ fun x => ↑(Y x)) + t • (V - U))
  rw [sub_sub_cancel, show (φ ∘ fun x => ↑(Y x)) = _ from funext fun _ => map_intCast φ _]
  intro t
  rw [smul_sub, ← add_sub_assoc, sub_eq_add_neg, ← neg_smul]
  apply PairVanishes.add_base
  have hV : V ∈ packet L B p := galois_mem_packet hT.packet_mem σ
  have hd := add_mem_packet packetY (smul_mem_packet hV t) hwidth
  rw [max_self] at hd
  apply PairVanishes.of_zcl_left hU
  rintro _ ⟨a, ha, rfl⟩
  apply PairVanishes.of_zcl_right hd
  rintro _ ⟨b, hb, rfl⟩
  exact (hsep a b (ha.mono (by linarith only) le_rfl) hb).map qbar.val.toRingHom

lemma transfer_rate {d g : ℝ} (hd : 1000 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hrate : 10^4 * √θ * d ≤ g) :
    2 * (d+100) * θ + 400 * √θ ≤ g/2 := by
  have h : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]

lemma transfer_cost {h g : ℝ} (hB : 1000 ≤ B) (hh : 1000 ≤ h) (hg : 0 < g) (hg' : g ≤ 1) :
    B + 10^6 * (B+1) * (h+100)/g + 4 < 10^10 * B * h/g / 4 := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ B by linarith)]

lemma target_int {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) :
    ∃ y : X → ℤ, (∀ x, |(y x : ℝ)| ≤ 1) ∧ (fun x => (y x : ℂ)) = Y := by
  classical
  refine ⟨fun x => if Y x = 0 then 0 else 1, fun x => ?_, funext fun x => ?_⟩
  all_goals rcases hY.zero_or_one x with h|h <;> simp [h]

public theorem Transfer.assemblyStep [Multiplicity] : Transfer where
  obstruction {X L Y w} hY hwidth {B h g d θ} hB hX hg hg' hd hdh hexpensive hθ hθ' hrate
      {H δ Q P} hH _ hQ hP hsaving href {U} hU hclose := by
    obtain ⟨y, hy, rfl⟩ := target_int hY
    have := hY.finite
    let := Fintype.ofFinite X
    have hB₀ : 0 ≤ B := by linarith only [hB]
    have hh : 1000 ≤ h := hd.trans hdh
    have hh₀ : 0 ≤ h := by linarith only [hh]
    have hev := Multiplicity.exists_sep hY hwidth (B := B+1) (h := h+100)
      (by linarith only [hB])
      (hX.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only))
      hg (d := d+100) (by linarith only [hd, hg']) (by linarith only [hd])
      (by linarith only [hdh]) (fun T => (hexpensive T).mono (by linarith only))
      hθ.le (by linarith only [hθ']) (transfer_rate hd hθ hθ' hrate)
    obtain ⟨n, hn, f, hf, hne, hsep⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℕ)).and hev).exists
    rw [← add_assoc] at hsep
    have hdCard : (Fintype.card X : ℝ) ≤ exp B := by
      rw [← Nat.card_eq_fintype_card]
      exact hX.trans (pow_le_exp hB₀)
    have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
    have hc := transfer_cost hB hh hg hg'
    have hv : PairVanishes f (θ/2) U (fun x => (y x : ℂ)) := by
      apply PairVanishes.of_zcl_left hU
      rintro _ ⟨T, hT, rfl⟩
      exact saving_vanish hy (hY.tp.mono (by linarith only [hd])) hwidth hn hB₀ hdCard hf'
        hsep hθ.le hQ (by linarith only [hc, hsaving, hH]) hT
    have hv' := hv.add_base (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at hv'
    exact hv'.far (H := 0) (P := P/2) hn hdCard hf'
      (by simpa using hy) (by simpa [splitDot_zero] using hne) (by positivity)
      (by linarith only [hc, href])
      (fun x => by rw [zero_sub]; exact (hclose x).trans <| pow_neg_le_exp hP)

end OAI.NumberTheory.Transcendence.Tensor.Dual
