module

public import OAI.Yamabe.TorusCap.Boundary.CompactnessField
public import OAI.Yamabe.TorusCap.Boundary.CompactnessTame
public import OAI.Yamabe.TorusCap.Boundary.CompactnessEnergy
public import OAI.Yamabe.TorusCap.FourierBlockData
import OAI.Yamabe.TorusCap.FourierBlock
import OAI.Yamabe.TorusCap.BoundaryTemporalGaugeSliceData
import OAI.Yamabe.TorusCap.Boundary.WeakODE
import OAI.Yamabe.Manifolds.Smooth.LinearMaps
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-! # Fitting a temporal solution to the collar mode system -/

noncomputable section
namespace Yamabe.TorusCap.Boundary.Compactness

open Manifolds Monopole Collar TemporalGauge Sobolev OAI.Yamabe.Boundary
open Set
open scoped Yamabe.NormedInstances

set_option autoImplicit false
set_option maxSynthPendingDepth 8

local notation "Freq" => Fin 3 → ℤ

/-! ## The initial decay estimate -/

theorem good_direction :
    ∃ D : ℝ, 0 < D ∧ ∀ k : Freq, ∃ i, 1 + ‖k‖ ≤ D * (1 + |freq k (Hexagonal.e i)|) := by
  obtain ⟨C, hC, hc⟩ := bound_mu
  refine ⟨C * 2, by positivity, fun k => ?_⟩
  let f i := |freq k (Hexagonal.e i)|
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨i, (hc k).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mu_sq]
  calc
    _ ≤ 1 + ∑ _ : Fin 3, f i ^ 2 := by
      gcongr 2 with j hj
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hi j hj) _
    _ = 1 + 3 * (f i ^ 2) := by simp
    _ ≤ (2 * (1 + f i)) ^ 2 := by
      nlinarith [show 0 ≤ f i from abs_nonneg _]

theorem nabla_lower (K : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : Freq, ∃ i, ∀ θ : TorusAngles, ‖θ‖ ≤ K → ∀ x,
      (1 + ‖k‖) * ‖x‖ ≤ D * (‖x‖ + ‖nablaBlock θ k i x‖) := by
  let L i := TangentialFiber.adjoint ∘L TangentialFiber.connectionComponent i ∘L flatReference
  let S := ∑ i, ‖L i‖
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨C, hC, hc⟩ := good_direction
  refine ⟨C * (1 + S * |K|), by positivity, fun k => ?_⟩
  obtain ⟨i, hi⟩ := hc k
  refine ⟨i, fun θ hθ x => ?_⟩
  have hL : ‖L i θ‖ ≤ S * |K| := (L i).le_opNorm_of_le (hθ.trans (le_abs_self K))
    |>.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ‖L i‖) (by intros; positivity) (Finset.mem_univ i))
      (abs_nonneg _))
  have he : freq k (Hexagonal.e i) • CoefficientPair.J x =
      nablaBlock θ k i x - CoefficientPair.map (L i θ) x := by
    simp [nablaBlock, L]

  have h : |freq k (Hexagonal.e i)| * ‖x‖ ≤ ‖nablaBlock θ k i x‖ + S * |K| * ‖x‖ := by
    nth_rw 1 [← CoefficientPair.norm_J x]
    rw [← Real.norm_eq_abs, ← norm_smul, he]
    refine (norm_sub_le ..).trans (add_le_add le_rfl ?_)
    exact (CoefficientPair.map (L i θ)).le_of_opNorm_le (by simpa using hL) x
  refine (mul_le_mul_of_nonneg_right hi (norm_nonneg x)).trans ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith only [h, show 0 ≤ S * |K| * ‖nablaBlock θ k i x‖ by positivity]

theorem recur_bound {w D C : ℝ} (hw : 0 ≤ w) (hD : 0 ≤ D) (x : ℕ → ℝ) (n : ℕ)
    (h : ∀ j ≤ n, x j ≤ C) (hstep : ∀ j < n, w * x j ≤ D * (x j + x (j+1))) :
    w ^ n * x 0 ≤ (2 * D) ^ n * C := by
  induction n generalizing x with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    calc
      _ = w ^ n * (w * x 0) := by ring
      _ ≤ w ^ n * (D * (x 0 + x 1)) := by gcongr 1; exact hstep 0 (by omega)
      _ = D * (w ^ n * x 0 + w ^ n * x 1) := by ring
      _ ≤ D * ((2 * D) ^ n * C + (2 * D) ^ n * C) := by
        gcongr 2
        · exact ih x (fun j hj => h j (by omega)) (fun j hj => hstep j (by omega))
        · exact ih (fun j => x (j+1)) (fun j hj => h _ (by omega))
            (fun j hj => hstep (j+1) (by omega))
      _ = _ := by ring

attribute [local instance] unitAddCircle_probability
open MeasureTheory in
theorem pair_bound {u : Tor3 → TangentialFiber} (hu : Continuous u)
    {C : ℝ} (h : ∀ y, ‖u y‖ ≤ C) (k : Freq) :
    ‖pair3 u k‖ ≤ 4 * C := by
  have hc (k : Freq) : ‖hartleyCoefficient u k‖ ≤ 2 * C := by
    refine (norm_hartleyCoefficient_le hu k).trans ?_
    gcongr
    simpa using integral_mono (μ := volume)
      (integrable_torus hu.norm) (integrable_const C) h
  exact (norm_pair_le u k).trans ((add_le_add (hc k) (hc (-k))).trans_eq (by ring))

theorem const_bound (v : TangentialFiber) (k : Freq) :
    (1 + ‖k‖) ^ 4 * ‖pair3 (fun _ => v) k‖ ≤ 2 * ‖v‖ := by
  have he : (fun _ : Tor3 => v) = (fun y => cas 0 y • v) := by ext; simp [cas_zero_freq]
  refine (mul_le_mul_of_nonneg_left (norm_pair_le _ _) (by positivity)).trans ?_
  rw [he, hartleyCoefficient_smul_const]
  by_cases hk : k = 0
  · subst k; simp [hartleyCoefficient_cas, two_mul]
  · simp [hartleyCoefficient_cas, hk]

theorem pair_add {u v : Tor3 → TangentialFiber} (hu : Continuous u) (hv : Continuous v)
    (k : Freq) : pair3 (u+v) k = pair3 u k + pair3 v k := by
  unfold pair3
  rw [hartleyCoefficient_add hu hv]
  rfl

theorem pair_smul (c : ℝ) (u : Tor3 → TangentialFiber)
    (k : Freq) : pair3 (c • u) k = c • pair3 u k := by
  unfold pair3
  rw [hartleyCoefficient_smul]
  rfl

theorem smooth_nabla (θ : TorusAngles) (i : Fin 3) {u : Tor3 → TangentialFiber} {n : ℕ∞}
    (hu : Smooth (n+1) u) : Smooth n (nablaTangentialFiber θ i u) :=
  (smooth_sliceDerivative hu i).add ((hu.of_le le_self_add).clm _)

theorem continuous_boundary (θ : TorusAngles) {u : Tor3 → TangentialFiber} (hu : Smooth 1 u) :
    Continuous (boundaryHessian θ u) := by
  unfold boundaryHessian
  apply continuous_finsetSum
  intro i _
  exact (TangentialFiber.sym i).continuous.comp (smooth_nabla θ i (n := 0) (by simpa using hu)).continuous

theorem covIter_succ (θ : TorusAngles) (i : Fin 3) (u : Tor3 → TangentialFiber) (j : ℕ) :
    covIter θ i (j+1) u = nablaTangentialFiber θ i (covIter θ i j u) :=
  Function.iterate_succ_apply' _ _ _

theorem smooth_cov (θ : TorusAngles) (i : Fin 3) {u : Tor3 → TangentialFiber} (hu : Smooth 4 u)
    (j n : ℕ) (hn : n + j ≤ 4) :
    Smooth n (covIter θ i j u) := by
  induction j generalizing n with
  | zero => exact hu.of_le (by exact_mod_cast show n ≤ 4 by omega)
  | succ j ih =>
    rw [covIter_succ]
    apply smooth_nabla
    simpa using ih (n+1) (by omega)

/-- Decay through order four from the clamp. -/
theorem fourth (C K : ℝ) :
    ∃ E : ℝ, 0 < E ∧ ∀ {b θ z}, TemporalBounds C (side b) θ z → ‖θ‖ ≤ K →
      ∀ t ∈ span, ∀ k, frequencyWeight 4 k * ‖pair3 (field b z t) k‖ ≤ E := by
  obtain ⟨D, hD, hdir⟩ := nabla_lower K
  let e := (2 * D)^4 * (4 * C) + 2 * (‖flatReference‖ * K)
  refine ⟨max 1 e, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro b θ z hz hθ t ht k
  refine le_max_of_le_right ?_
  obtain ⟨i, hi⟩ := hdir k
  let u := field b z t - fun _ => flatReference θ
  have hu : Smooth 4 u := (hz.smooth_field ht).sub smooth_const
  let w := 1 + ‖k‖
  have hw : 0 ≤ w := by unfold w; positivity
  have hu4 : w^4 * ‖pair3 u k‖ ≤ (2 * D)^4 * (4 * C) := by
    refine recur_bound hw hD.le (fun j => ‖pair3 (covIter θ i j u) k‖) 4 ?_ ?_
    · intro j hj
      refine pair_bound (smooth_cov θ i hu j 0 (by omega)).continuous ?_ k
      exact fun y => hz.bounds i j hj _ (half_mem b ht y)
    · intro j hj
      have hr : Smooth 1 (covIter θ i j u) := by simpa using smooth_cov θ i hu j 1 (by omega)
      have he : pair3 (nablaTangentialFiber θ i (covIter θ i j u)) k =
          nablaBlock θ k i (pair3 (covIter θ i j u) k) := cfPair_nablaTangentialFiber hr θ i k
      rw [covIter_succ, he]
      exact hi θ hθ _
  have hm : frequencyWeight 4 k = w^4 := by simp [frequencyWeight, w]
  have he : field b z t = u + fun _ => flatReference θ := (sub_add_cancel _ _).symm
  rw [hm, he, pair_add hu.continuous continuous_const]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hw _)).trans ?_
  rw [mul_add]
  refine add_le_add hu4 ((const_bound _ k).trans ?_)
  exact mul_le_mul_of_nonneg_left (flatReference.le_opNorm_of_le hθ) (by norm_num)

/-! ## Mode ODE -/

variable {b : Bool} {θ : TorusAngles} {z : Configuration Cyl} {C : ℝ}

def modeU (b : Bool) (z : Configuration Cyl) (k : Freq) (t : ℝ) : CoefficientPair TangentialFiber :=
  pair3 (field b z t) k

def modeB (b : Bool) (θ : TorusAngles) (k : Freq) :
    CoefficientPair TangentialFiber →L[ℝ] CoefficientPair TangentialFiber :=
  sign b • hessianBlock θ k

def modeF (b : Bool) (θ : TorusAngles) (z : Configuration Cyl) (k : Freq) (t : ℝ) :
    CoefficientPair TangentialFiber :=
  let u := field b z t
  sign b • (CoefficientPair.map (tangentialPotential θ) (pair3 u k) -
    pair3 (fun y => quad (u y) (u y)) k)

theorem mode_ode (h : TemporalBounds C (side b) θ z) (k : Freq)
    {t : ℝ} (ht : t ∈ span) :
    HasDerivWithinAt (modeU b z k)
      (modeF b θ z k t - modeB b θ k (modeU b z k t)) span t := by
  let u := field b z
  let q (t : ℝ) (y : Tor3) := quad (u t y) (u t y)
  let v (t : ℝ) := -sign b • (boundaryHessian 0 (u t) + q t)
  have hd : HasDerivWithinAt (modeU b z k) (pair3 (v t) k) span t :=
    derivative_pair (g := v) (h.smoothOn_field.of_le (by decide))
      (fun _ ht => h.evol ht) k ht
  have hu : Smooth 1 (u t) := (h.smooth_field ht).of_le (by decide)
  have hq : Continuous (q t) := (quad.continuous.comp hu.continuous).clm_apply hu.continuous
  have hb : pair3 (boundaryHessian 0 (u t)) k = hessianBlock 0 k (pair3 (u t) k) :=
    cfPair_boundaryHessian hu 0 k

  have hshift := hessianBlock_add 0 θ k
  rw [zero_add] at hshift
  have he : modeF b θ z k t - modeB b θ k (modeU b z k t) = pair3 (v t) k := by
    change sign b • (CoefficientPair.map (tangentialPotential θ) (pair3 (u t) k) - pair3 (q t) k) -
      sign b • hessianBlock θ k (pair3 (u t) k) = _
    unfold v
    rw [pair_smul, pair_add (continuous_boundary 0 hu) hq, hb, hshift,
      add_apply, neg_smul, ← smul_neg, ← smul_sub]
    congr 1
    abel
  rwa [he]

/-! ## Uniform half-systems -/

variable {I : Type*}

theorem families (I : Type*) (C K : ℝ) :
    ∃ D : ℝ, ∀ (b : Bool) (θ : I → TorusAngles) (z : I → Configuration Cyl),
      (∀ i, TemporalBounds C (side b) (θ i) (z i)) →
      (∀ i, ‖θ i‖ ≤ K) →
      (∀ i k, divBlock (θ i) k (modeU b (z i) k 0) = 0) →
      FamilyHalf (fun p : I × (Freq) => 1 + ‖p.2‖)
        (fun p => modeB b (θ p.1) p.2) (fun p => divBlock (θ p.1) p.2)
        (fun p => modeU b (z p.1) p.2) (fun p => modeF b (θ p.1) (z p.1) p.2)
        D len := by
  obtain ⟨D, hD, hb⟩ := block_bounds K
  refine ⟨D, ?_⟩
  intro b θ z hz hθ hc
  obtain ⟨E, hE, he⟩ := fourth C K
  have h4 (i) (t) (ht : t ∈ span) (k) :
      frequencyWeight 4 k * ‖modeU b (z i) k t‖ ≤ E :=
    he (hz i) (hθ i) t ht k
  constructor
  · rintro ⟨i, k⟩
    change HalfSystem (modeB b (θ i) k) (divBlock (θ i) k) _ _ _ _ _
    obtain ⟨hB, hdiv, hlo⟩ := hb (θ i) (hθ i) k
    refine ⟨hD.le, le_add_of_nonneg_right (norm_nonneg _), hc i k,
      fun _ ht => mode_ode (hz i) k ht, ?_, ?_, ?_, hdiv, ?_⟩
    · intro x y
      simp only [modeB, smul_apply, real_inner_smul_left, real_inner_smul_right]
      exact congrArg _ (hessianBlock_symm _ _ x y)
    · intro x; simp [modeB, div_hessianBlock]
    · rwa [modeB, norm_smul, sign_norm, one_mul]
    · intro x
      rw [modeB, smul_apply, norm_smul, sign_norm, one_mul]
      exact hlo x
  · intro a ha
    refine ⟨E, hE, ?_⟩
    rintro ⟨i, k⟩ t ht
    have hw : 1 ≤ frequencyWeight 4 k := Real.one_le_rpow
      (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (h4 i t ⟨ht.1, ht.2.trans_lt ha⟩ k)

  · intro s hs a ha
    obtain ⟨T, hT, htame⟩ := tame_forcing quad E (‖tangentialPotential‖ * K) hs
    refine ⟨T, hT, ?_⟩
    rintro N hN t ht M hM hu ⟨i, k⟩
    have hspan : t ∈ span := ⟨ht.1, ht.2.trans_lt ha⟩
    have hL : ‖CoefficientPair.map (tangentialPotential (θ i))‖ ≤ ‖tangentialPotential‖ * K := by
      rw [CoefficientPair.norm_map]
      exact tangentialPotential.le_opNorm_of_le (hθ i)
    exact htame _ ((hz i).smooth_field hspan).continuous (h4 i t hspan)
      _ hL _ (sign_norm b) hN.le hM (fun j => hu (i, j)) k

theorem smooth_of_mode_decay (l : Ultrafilter I)
    {z : I → Configuration Cyl} {θ : I → TorusAngles}
    (h : ∀ i, TemporalBounds C (side b) (θ i) (z i))
    (hd : ∀ s : ℝ, ∀ a < len, Decay (fun p : I × (Freq) => (1 + ‖p.2‖) ^ s)
      (fun p => modeU b (z p.1) p.2) a) :
    TemporalGaugeSmooth l (side b) z := by
  apply smooth_of_decay l h
  intro s a ha
  obtain ⟨D, _, hD⟩ := hd s a ha
  exact ⟨D, fun i t ht k =>
    (mul_le_mul_of_nonneg_left (norm_cf_le_pair _ k) (by unfold frequencyWeight; positivity)).trans
      (hD (i, k) t ht)⟩

/-! ## Boundary flux criterion -/

open scoped RealInnerProductSpace

/-- The boundary properties used: longitudinal component vanishes
and the energy on the right does not exceed that on the left. -/
public structure Flux (k : Freq) (θ φ : TorusAngles) (x y : CoefficientPair TangentialFiber) :
    Prop where
  left : divBlock θ k x = 0
  right : divBlock φ k y = 0
  le : ⟪hessianBlock φ k y, y⟫ ≤ ⟪hessianBlock θ k x, x⟫

/-- Mode pair of the tangential trace. -/
@[expose] public def seamMode (z : Configuration Cyl) (k : Freq) : CoefficientPair TangentialFiber :=
  pair3 (fun y => (pack (z (0,y))).tan) k

theorem modeU_zero (b : Bool) (z : Configuration Cyl) (k : Freq) :
    modeU b z k 0 = seamMode z k := by
  have he : field b z 0 = fun y => (pack (z (0,y))).tan := by
    funext y; simp [field]
  rw [modeU, he]
  rfl

/-- Smoothing under a boundary flux condition. -/
public theorem smooth_pair (l : Ultrafilter I)
    {K : ℝ} {θ φ : I → TorusAngles} {zL zR : I → Configuration Cyl}
    (hL : ∀ i, TemporalBounds C .neg (θ i) (zL i))
    (hR : ∀ i, TemporalBounds C .pos (φ i) (zR i))
    (hθ : ∀ i, ‖θ i‖ ≤ K) (hφ : ∀ i, ‖φ i‖ ≤ K)
    (hf : ∀ i k, Flux k (θ i) (φ i) (seamMode (zL i) k) (seamMode (zR i) k)) :
    TemporalGaugeSmooth l .neg zL ∧ TemporalGaugeSmooth l .pos zR := by
  obtain ⟨D, fam⟩ := families I C K
  have left := fam false θ zL hL hθ (fun i k => by
    rw [modeU_zero]; exact (hf i k).left)
  have right := fam true φ zR hR hφ (fun i k => by
    rw [modeU_zero]; exact (hf i k).right)
  have hflux (i : I) (k : Freq) :
      let x := modeU false (zL i) k 0
      let y := modeU true (zR i) k 0
      ⟪modeB false (θ i) k x, x⟫ + ⟪modeB true (φ i) k y, y⟫ ≤ 0 := by
    simp only [modeU_zero, modeB, smul_apply, real_inner_smul_left,
      show sign false = -1 from rfl, show sign true = 1 from rfl]
    linarith only [(hf i k).le]
  have both := FamilyHalf.rapid_pair (by norm_num [len]) left right
    (fun p => hflux p.1 p.2)
  exact ⟨smooth_of_mode_decay l (b := false) hL (fun s a ha => (both s a ha).1),
    smooth_of_mode_decay l (b := true) hR (fun s a ha => (both s a ha).2)⟩

end Yamabe.TorusCap.Boundary.Compactness

end

end OAI
