module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.LiftSpec
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer

import OAI.NumberTheory.Transcendence.Arith.Adelic.Often
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Tensor.Robust.NoisyPrice
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Dual.Separation
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval


noncomputable section

open scoped Classical

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Lift

open Tensor Tensor.Robust Tensor.Dual
open Filter

/-! ## Noisy mesh robustness with Frobenius tolerance -/

section Energy
open Twirl
variable {X : Type} [Fintype X] [AddCommGroup X] (H : AddSubgroup X)
    {Y : X → ℂ} {n : ℕ}

lemma packet_approx' (hind : Y = fun x => ind (x ∈ H))
    (hn : 0 < n)
    {V : X → ℂ} (h : Scaled H V Y n)
    {Z D : X → ℂ} (he : energy (V-Z-D) ≤ ((2:ℝ)^(26*n))⁻¹ * energy Y) :
    ∃ v : Fin (samples n) → Seed H,
      energy (Y - Twirl.packet H v Z - Twirl.packet H v D) ≤
        ((2:ℝ)^n)⁻¹ ^ 2 * energy Y := by
  obtain ⟨v, hv⟩ := h.sparse H hind
  refine ⟨v, ?_⟩
  rw [← LinearMap.sum_apply] at hv
  let P := Twirl.packet H v
  change energy (P V - Y) ≤ _ at hv
  have hd : energy (P (V-Z-D)) ≤ ((2:ℝ)^(6*n))⁻¹ * energy Y := by
    rw [show P = ∑ i, run H (v i) by rfl, LinearMap.sum_apply]
    apply (energy_sum_le_card_sq fun i => (energy_run H (v i) _).le.trans he).trans
    rw [Fintype.card_fin, samples, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
    simp only [pow_mul, ← inv_pow]
    rw [pow_right_comm _ n 2, ← mul_pow]
    norm_num
  rw [show Y - P Z - P D = P (V-Z-D) - (P V - Y) by rw [map_sub, map_sub]; abel]
  apply (energy_sub ..).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hd hv) (by norm_num)).trans
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  apply (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity)).trans
  rw [pow_mul, ← inv_pow, ← mul_pow, ← inv_pow (2:ℝ) n, pow_right_comm _ n 2]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

lemma noisy_robust [BlockObstruction] {b : Book} {U : b.Index → ℂ} (hU : Noisy b U)
    {u v : ℕ} {g h : ℝ}
    (hg : 1000 < g) (hh : 0 ≤ h + 1000)
    (hslope : u * (h + 1000) < v * (g - 1000)) :
    ∀ᶠ n : ℕ in atTop, ∃ c : ℂ,
      ∀ Z D : (Fin n → b.Index) → ℂ,
        TP (b.layout.pow n) Z ((b.cost - g) * n) →
        TP (b.layout.pow n) D ((b.cost + h) * n) →
        (∀ x, DivBy (Z x) (-↑(u*n))) →
        (∀ x, DivBy (D x) (↑v * ↑n)) →
        ¬energy (Robust.realPart (c • tpow U n) - Z - D) ≤
          ((2:ℝ)^(26*n))⁻¹ * energy (tpow b.tensor n) := by
  have hb := hU.isBinary
  have ht : IsTarget b.layout b.tensor b.cost :=
    IsTarget.pi (fun _ => .triple ..)
  have hi : b.tensor = fun x => ind (x ∈ b.diag) := by
    funext x
    rcases ht.zero_or_one x with e | e <;> simp [b.mem_diag, e]
  filter_upwards [energy_obstruction b.diag hb ht ht.tp hi b.amplifies
    (sub_pos.mpr hg) hh hslope, eventually_gt_atTop 0] with n hno hn
  obtain ⟨c, hc⟩ := exists_scale b.diag hi hU.error n
  refine ⟨c, ?_⟩
  intro Z D hZ hD hdZ hdD he
  let K := many b.diag (Fin n)
  have hb' : Binary (b.layout.pow n) := Binary.array fun _ => hb
  have hw := hU.width.subset (b.layout.supp_pow n)
  obtain ⟨s, hs⟩ := packet_approx' K (ind_pow b.diag n hi) hn hc he
  rw [show b.cost-(g-1000) = b.cost-g+1000 by ring, ← add_assoc] at hno
  exact hno _ _ (packet_tp K s hb' hw hZ) (packet_tp K s hb' hw hD)
    (packet_divisible K s hb' hdZ) (packet_divisible K s hb' hdD) hs

end Energy

/-! ## Linear lift of powers -/

variable {I X : Type} [Fintype I] {n : ℕ} {B : ℝ}

def cols (A : I → X → ℤ) (n : ℕ) (w : Fin n → I) : (Fin n → X) → ℤ :=
  tpi (A ∘ w)

omit [Fintype I] in
lemma cols_cast (A : I → X → ℤ) (w : Fin n → I) :
    (fun x => (cols A n w x : ℂ)) = tpi fun k x => (A (w k) x : ℂ) := by
  funext; simp [cols]

lemma act_tpi (A : I → X → ℤ) (z : Fin n → I → ℂ) :
    act (cols A n) (tpi z) = tpi fun k => act A (z k) := by
  funext
  simp [act_apply, Fintype.prod_sum, cols, Finset.prod_mul_distrib]

lemma act_tpow (A : I → X → ℤ) (n : ℕ) (z : I → ℂ) :
    act (cols A n) (tpow z n) = tpow (act A z) n :=
  act_tpi ..

lemma act_real (A : I → X → ℤ) (z : I → ℂ) :
    act A (Robust.realPart z) = Robust.realPart (act A z) := by
  funext
  simp [act_apply, Robust.realPart]

lemma act_split (A : I → X → ℤ) (n j : ℕ) (z d : I → ℂ) :
    act (cols A n) (splitPower n j z d) = splitPower n j (act A z) (act A d) := by
  have rep {J : Type} (s t : J → ℂ) : splitPower n j s t =
      ∑ r ∈ Finset.univ.powersetCard j, tpi fun k => if k ∈ r then t else s := by
    funext; simp [Finset.sum_apply, ite_apply, splitPower_sum_ite]
  rw [rep, rep, map_sum]
  simp only [act_tpi, apply_ite (act A)]

lemma div_act (A : I → X → ℤ) {z : I → ℂ} {d : ℤ} (h : ∀ i, DivBy (z i) d)
    (x : X) : DivBy (act A z x) d := by
  rw [act_apply]
  apply DivBy.sum
  intro i _
  obtain ⟨k, hk⟩ := h i
  exact ⟨k * A i x, by rw [hk, Int.cast_mul, mul_assoc]⟩

lemma tp_act [Finite X] {L : Layout Plane X} (hw : Width L.supp 100)
    (hB : 0 ≤ B) (hI : (Fintype.card I : ℝ) ≤ 2 ^ B)
    {p : ℝ} {A : I → X → ℤ}
    (h : ∀ i, TP L (fun x => A i x) (p + B))
    (z : I → ℂ) : TP L (act A z) (p + 101 * B) := by
  have hb : bits I ≤ B := by
    rcases isEmpty_or_nonempty I with _ | _
    · rw [bits_subsingleton]; exact hB
    · exact (bits_le_iff I B).mpr hI
  apply ((TP.sum hw (fun i => (h i).smul (z i))).congr (fun x => (act_apply A z x).symm)).mono
  linarith only [hb]

variable {b : Book} {Λ : I → b.Index → ℤ}

namespace Bounded

lemma nonneg (h : Bounded b Λ B) : 0 ≤ B := by linarith only [h.large]

lemma card_word (h : Bounded b Λ B) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ 2 ^ (B * n) :=
  word_card (by rw [Nat.card_eq_fintype_card]; exact h.card) n

lemma size_word (h : Bounded b Λ B) (i : Fin n → I) :
    energy (fun x => cols Λ n i x) ≤ 2^(B*n) * energy (tpow b.tensor n) := by
  rw [cols_cast, energy_pi, energy_pow, Real.rpow_mul_natCast (by norm_num), ← mul_pow]
  apply (Finset.prod_le_prod₀ (fun _ _ => energy_nonneg _) (fun k _ => h.size (i k))).trans
  simp

lemma expensive (h : Bounded b Λ B) (hw : Width b.layout.supp 100)
    (z : (Fin n → I) → ℂ) :
    TP (b.layout.pow n) (act (cols Λ n) z) ((b.cost + 101*B)*n) := by
  rw [add_mul, mul_assoc 101]
  apply tp_act (hw.subset (b.layout.supp_pow _)) (mul_nonneg h.nonneg (Nat.cast_nonneg n))
    (h.card_word n)
  intro i
  rw [cols_cast]
  exact (TP.tpi (fun k => h.price (i k))).mono (le_of_eq (by simp; ring))

end Bounded

/-! ## Mesh -/

def cheap (b : Book) (Λ : I → b.Index → ℤ) (n : ℕ) :
    Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {Z | IsSymmetric Z ∧
    TP (b.layout.pow n) (act (cols Λ n) Z) ((b.cost - 50000) * n)}

/-- Separation is in raw coordinates. A putative mesh approximation
lifts integrally, giving a contradiction to noisy robustness. -/
lemma far [BlockObstruction]
    (h : Bounded b Λ B)
    {z : I → ℂ} (hU : Noisy b (act Λ z))
    {u v : ℕ} (hslope : u * (101*B + 1000) < v * (40000 - (1000:ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∃ c : ℂ,
      ¬ ∃ a d : (Fin n → I) → ℤ,
        (fun w => (a w : ℂ)) ∈ cheap b Λ n ∧
        ∀ w, |(c * tpow z n w).re - a w / (2^(u*n) : ℤ) -
            (2^(v*n) : ℤ) * (d w : ℝ)| ≤ (2:ℝ)^(-2*B*n) := by
  filter_upwards [
    noisy_robust hU (by norm_num) (by linarith only [h.large]) hslope,
    eventually_tp_span (I := I) (S := Plane) hU.width.nonneg (show (0:ℝ) < 10000 by norm_num)]
  rintro n ⟨c, hc⟩ ht
  refine ⟨c, ?_⟩
  rintro ⟨a, d, ha, herr⟩
  let Z := ((2 : ℂ)^(u*n))⁻¹ • (fun w => (a w : ℂ))
  let D := (2 : ℂ)^(v*n) • (fun w => (d w : ℂ))
  refine hc (act (cols Λ n) Z) (act (cols Λ n) D) ?_ (h.expensive hU.width D)
    (div_act _ ?_) (div_act _ ?_) ?_
  · rw [show (b.cost - 40000)*n = (b.cost - 50000)*n + 10000*n by ring]
    have hZ : Z ∈ cheap b Λ n := Submodule.smul_mem _ _ ha
    exact ht _ _ (hU.width.subset (b.layout.supp_pow n)) (act (cols Λ n)) _ _
      (fun _ h => h.1) (fun _ h => h.2) _ hZ
  · exact fun w => ⟨a w, by rw [zpow_neg, zpow_natCast]; rfl⟩
  · exact fun w => ⟨d w, by rw [← Nat.cast_mul, zpow_natCast]; rfl⟩
  · rw [← act_tpow, ← map_smul, ← act_real, ← map_sub, ← map_sub]
    apply le_trans (energy_act (energy_nonneg _) (h.card_word n) h.size_word ?_)
    · apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      exact neg_le_neg <| mul_le_mul_of_nonneg_right (by linarith only [h.large]) (Nat.cast_nonneg n)
    · intro w
      specialize herr w
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at herr
      simpa [Robust.realPart, Z, D, div_eq_inv_mul, mul_assoc] using herr

/-! ## Dual probe, annihilating with multiplicity -/

lemma params (hB : 10^6 ≤ B) :
    ∃ u v : ℕ, u * (101*B + 1000) < v * (40000 - (1000:ℝ)) ∧
      20*B ≤ u ∧ (v : ℝ) + 10*B ≤ 2*B^2 := by
  refine ⟨⌈20*B⌉₊, ⌈B^2⌉₊, ?_, Nat.le_ceil _, ?_⟩
  · have hp : 0 ≤ B := by linarith
    calc
      _ < (20*B + 1) * (101*B + 1000) :=
        mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) (by positivity)
      _ ≤ _ := by nlinarith [Nat.le_ceil (B^2)]
  · nlinarith [Nat.ceil_lt_add_one (sq_nonneg B)]

/-- A probe killing small integral points of the cheap subspace
already gives high order on the whole discounted packet:
low-weight split powers are in that subspace.
Direction coordinates can start at roots of unity.
-/
lemma kills_discounted
    (h : Bounded b Λ B)
    (hw : Width b.layout.supp 100)
    {f : (Fin n → I) → ℤ}
    (ann : ∀ x : (Fin n → I) → qbar, (∀ i, IsIntegral ℤ (x i)) →
      (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ 2^((B+1)*n)) →
      (∀ σ : qbar →+* ℂ, σ ∘ x ∈ cheap b Λ n) →
      (fun i => (f i : qbar)) ⬝ᵥ x = 0)
    (s : I → ℂ) (hs : s ∈ discounted b Λ B) (t : I → ℂ) :
    PairVanishes f B⁻¹ s t := by
  apply PairVanishes.of_zcl_left hs
  rintro _ ⟨a, ha, rfl⟩
  have ht : t ∈ zcl {v | ∃ d : I → qbar, (∀ i, IsOfFinOrder (d i)) ∧
      (fun i => (d i : ℂ)) = v} := by
    rw [show t = MvPolynomial.eval₂Hom qbar.val.toRingHom t ∘ MvPolynomial.X by
      ext; simp]
    refine mem_zcl_of_map_grid _ _ _ (fun _ => infinite_roots qbar) ?_ t
    exact fun d hd => ⟨d, hd, by ext; simp⟩
  apply PairVanishes.of_zcl_right ht
  rintro _ ⟨d, hd, rfl⟩
  suffices PairVanishes f B⁻¹ a d from this.map qbar.val.toRingHom
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine ann (splitPower n j a d)
    (isIntegral_splitPower ha.integral (fun i => isIntegral_root (hd i)) j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    refine norm_splitPower_le_bits (ha.house σ) (fun l => ?_) j i
    exact (σ.toMonoidHom.isOfFinOrder (hd l)).norm_eq_one.le.trans
      (Real.one_le_rpow (by norm_num) h.nonneg)
  · intro σ
    rw [show σ ∘ splitPower n j a d = splitPower n j (σ ∘ a) (σ ∘ d) from
      funext (map_splitPower σ _ _ _ _)]
    refine Submodule.subset_span ⟨fun e i => splitPower_perm _ _ _ _ i e, ?_⟩
    rw [act_split, show (50000:ℝ) = 10^5/2 by norm_num]
    have hB : 0 < B := by linarith only [h.large]
    refine tp_splitPower hw (by norm_num) (by linarith only [h.large]) (by positivity) ?_
      (ha.cheap σ) (tp_act hw h.nonneg h.card h.price _) hj hjn
    have hsqrt : √(B⁻¹) ≤ 1 := Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by linarith only [h.large]))
    rw [show 2 * (101 * B) * B⁻¹ = 202 by field_simp; ring]
    linarith only [hsqrt]

lemma probe [BlockObstruction] [Arith.TransferLaws]
    (h : Bounded b Λ B)
    {z : I → ℂ} (hU : Noisy b (act Λ z)) :
    ∃ (n : ℕ) (_ : 0 < n) (f : (Fin n → I) → ℤ),
      (∀ i, |(f i : ℝ)| ≤ 2^(2*B^2*n)) ∧
      splitDot f 0 z z ≠ 0 ∧
      (∀ s ∈ discounted b Λ B, ∀ t, PairVanishes f B⁻¹ s t) := by
  obtain ⟨u, v, hs, hu, hv⟩ := params h.large
  obtain ⟨n, ⟨c, hc⟩, hn⟩ := ((far h hU hs).and (eventually_gt_atTop 0)).exists
  obtain ⟨hgap, herr⟩ := mesh_numeric (I := I) (by linarith only [h.large])
    (by rw [Nat.card_eq_fintype_card]; exact h.card) hu hn
  obtain ⟨f, r, hr, hnon, agree, ann⟩ :=
    mesh_separate_restricted (cheap b Λ n) ⊤ le_top
      (fun i => (c * tpow z n i).re)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨w, d, hw, -, he⟩
        exact hc ⟨w, d, hw, fun i => (he i).trans herr⟩)
  have heq : r = fun i => (f i : ℝ) := by
    funext i
    simpa [dotProduct, Pi.single_apply] using (agree (Pi.single i 1) trivial).symm
  subst r
  refine ⟨n, hn, f, ?_, ?_, kills_discounted h hU.width ann⟩
  · intro i
    apply (hr i).trans
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
      ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n))
  · rw [splitDot_zero]
    intro e
    change (fun i => (f i : ℂ)) ⬝ᵥ tpow z n = 0 at e
    have : (fun i => (f i : ℂ)) ⬝ᵥ (c • tpow z n) = 0 := by
      rw [dotProduct_smul, e, smul_zero]
    apply hnon
    simpa [dotProduct] using congrArg Complex.re this

/-! ## Product-formula transfer -/

open Real (exp)
open Arith Arith.Emb

variable {H δ Q : ℝ}

lemma binary_exp {r : ℝ} (hr : 0 ≤ r) :
    (2:ℝ)^r ≤ exp r ∧ (2:ℝ)^(-r) ≤ exp (-(r/2)) := by
  have h : (0:ℝ) < 2 := by norm_num
  rw [Real.rpow_def_of_pos h, Real.rpow_def_of_pos h, Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos h) hr]
  · linarith [mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos h) hr]

lemma cost (hB : 10^6 ≤ B) (hH : 1 ≤ H) (hgain : B ^ 6 * H ≤ Q * δ) :
    B + 2*B^2 + 4 + H < B⁻¹ * (Q/2*δ) := by
  have hp : 0 < B := by linarith
  rw [lt_inv_mul_iff₀ hp]
  have h3 : 10^6 ≤ B^3 := hB.trans (le_self_pow₀ (by linarith) (by decide))
  have h1 : B + 2*B^2 + 4 + H ≤ 5*B^2 * H := by
    have h2 : B ≤ B^2 := le_self_pow₀ (by linarith) (by decide)
    nlinarith
  calc
    _ ≤ B * (5*B^2 * H) := by gcongr
    _ < _ := by
      have hh : 10 < B^3 := by linarith
      have hz : 0 < B^3 * H := mul_pos (by positivity) (by linarith)
      linarith only [mul_lt_mul_of_pos_right hh hz, hgain]

lemma envelope_vanish (h : Bounded b Λ B)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hgain : B ^ 6 * H ≤ Q * δ)
    (hn : 0 < n) {f : (Fin n → I) → ℤ}
    (hf : ∀ i, |(f i : ℝ)| ≤ 2^(2*B^2*n))
    (hkill : ∀ s ∈ discounted b Λ B, ∀ t, PairVanishes f B⁻¹ s t)
    {z : I → ℂ} (hz : z ∈ envelope b Λ B H δ Q) :
    PairVanishes f 0 z 0 := by
  apply PairVanishes.of_zcl_left hz
  rintro _ ⟨a, ha, rfl⟩
  suffices PairVanishes f 0 a 0 by
    simpa [Function.comp_def] using! this.map qbar.val.toRingHom
  obtain ⟨P, hP, hm, hP₀, hact⟩ :=
    ha.close.alloc none qbar.val.toRingHom (show 0 ≤ Q/2 by positivity)
  have ft := Set.finite_range a
  apply PairVanishes.step (θ' := B⁻¹) hn (h.card.trans (binary_exp h.nonneg).1)
    (fun i => (hf i).trans (binary_exp (by positivity)).1)
    (light_logsAff ft) hP hP₀
  · intro v i
    rw [norm_cHom]
    exact v.abv_le_exp_logsAff ft i
  · intro v i
    simp [Real.exp_pos, le_of_lt]
  · rw [mean_logsAff ft, sub_zero]
    exact (add_le_add le_rfl ha.height).trans_lt
      ((cost h.large hH hgain).trans_le
        (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr h.nonneg)))
  intro v hv
  have hnlogs := v.logsAff_nonneg ft
  obtain ⟨eq, σ, ⟨s, hs, herr⟩, rfl⟩ := hact v hv
  rw [eq, cHom_galois]
  let φ := qbar.val.toRingHom.comp (σ : qbar →+* qbar)
  refine ⟨φ ∘ a - s, fun x => ?_, fun t => ?_⟩
  · exact (herr x).trans ((binary_exp hQ).2.trans (Real.exp_le_exp.mpr
      (by simpa using sub_le_sub hnlogs (show Q/2 ≤ Q/2 from le_rfl))))
  · change PairVanishes f B⁻¹ (φ ∘ a - (φ ∘ a - s)) _
    rw [sub_sub_cancel]
    exact hkill s hs _

public theorem Criterion.assemblyStep [Arith.TransferLaws] [BlockObstruction] :
    Criterion where
  obstruction h hH hQ hgain hz hU := by
    obtain ⟨n, hn, f, hf, hnon, hkill⟩ := probe h hU
    have hv := envelope_vanish h hH hQ hgain hn hf hkill hz 0 (by simp)
    exact hnon (by simpa only [splitDot_zero] using hv)

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Lift
