module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Axis
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transfer of response

To isolate a probe from a joint configuration, send each of the other
auxiliary vectors to infinity. Their tangents tend to the pure auxiliary
directions. Subtract their limits from the tangent of the joint endpoint:
the remainder has almost the right norm and pairs at least 1 with the
isolated tangent, hence approximates it. Applying this also with a surrogate
tangent gives equality in velocity tests.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph

open Probability.Langlands

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X]
    [CAT0 X] {p : X} {b : Bath ι p} {M : Type} [AddCommGroup M] [Module ℂ M]
    (g : Graph b M)

lemma tangent_asymp (v : M) {e : Vec ι} (he : ‖e‖ = 1)
    (h : (g.radial v).Trace) :
    Tendsto (fun r ↦ dist ((g.line v (Real.exp r • e)).tangent p)
      (b.velPos (Herm.square e))) atTop (𝓝 0) := by
  suffices ht : Tendsto (fun r ↦ dist ((g.line v (Real.exp r • e)).tangent p)
      (b.velPos (Herm.square e)) ^ 2) atTop (𝓝 0) by
    simpa using ht.sqrt
  obtain ⟨C, _, hC⟩ := h.shrink' (show (0 : ℝ) < 1 from zero_lt_one)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ ↦ 0) (h := fun r ↦ 2 * C * variance (-r)) tendsto_const_nhds
    (by simpa using tendsto_variance_neg.const_mul (2 * C))
    (.of_forall (fun _ ↦ sq_nonneg _))
  filter_upwards [hC] with r hr
  rw [dist_sq_eq, Tits.tangent_speed, g.line_dist0 v
    (smul_ne_zero (Real.exp_ne_zero _) (unit_ne he)), b.dist_velPos_zero,
    Herm.norm_square, he]
  rw [mul_one, mul_one, Profile.cost, Profile.cost,
    scale_variance, scale_variance, sub_sub_sub_cancel_right, g.radial_eq v he,
    g.stroke_rebase v (unit_ne he), moveAx_self he,
    show r - 1 - r = -1 by ring, stroke, ax, ← b.ray_plus _ zero_le_one] at hr
  rw [Bath.velPos, ← Tits.tpair_eq]
  linarith [Tits.tpair_hinge (g.line v (Real.exp r • e)) (b.plus (Herm.square e))
    p zero_le_one]

variable {n : ℕ} {e : Fin n → Vec ι} {v : Fin n → M}
    {x : Fin n → Vec ι}

private lemma probe_sum {κ : Type} (s : Finset κ) (A : κ → Herm ι) (ξ : Tits X) :
    (∑ i ∈ s, b.probeV ξ (A i)) ≤ b.probeV ξ (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bath.probeV_zero]
  | @insert i s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (add_le_add le_rfl ih).trans (b.probeV_add ..)

private lemma subtract (i : Fin n) (H : Herm ι) (hH : ‖H‖ = 1)
    (he : Orthonormal ℂ e) (hx : LinearIndependent ℂ x) (S : Finset (Fin n))
    (hS : S = Finset.univ.erase i)
    (P : Herm ι) (hP : P = ∑ j ∈ S, Herm.square (e j))
    (J : Tits X) (hJ : J = g.ep v x)
    (E : ℝ) (hE : E = ∑ j ∈ S,
      dist (b.velPos (Herm.square (e j))) ((g.line (v j) (x j)).tangent p) * Real.sqrt n)
    (τ : Tits X) (hn : dist τ 0 = 1) (ha : 1 ≤ τ.tpair J p)
    (ho : ∀ j ∈ S, 0 ≤ b.probeV τ (-Herm.square (e j))) :
    |pairing (coneAdd (J.tangent p) (b.velPos (-P))) (b.velPos H) - b.probeV τ H| ≤
      Real.sqrt (2 * E) := by
  have hcard : (S.card : ℝ) = n - 1 := by
    rw [hS, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub i.pos, Nat.cast_one]
  have hnorm : ‖P‖ ^ 2 = n - 1 := by
    rw [← real_inner_self_eq_norm_sq, hP, sum_inner, ← hcard]
    refine (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl ?_).trans (by simp)
    intro j hj
    rw [inner_sum, Finset.sum_eq_single_of_mem j hj, real_inner_self_eq_norm_sq,
      Herm.norm_square, he.norm_eq_one]
    · norm_num
    · intro k _ hkj
      rw [Herm.inner_square_square, he.inner_eq_zero hkj.symm]; simp
  have hjsq : dist (J.tangent p) 0 ^ 2 = n := by
    rw [Tits.tangent_speed, hJ, g.sq v hx]
  have hpos : 0 ≤ b.probeV τ (-P) := by
    rw [hP, ← Finset.sum_neg_distrib]
    exact (Finset.sum_nonneg ho).trans (probe_sum ..)
  have hl : (n : ℝ) - 1 - E ≤ b.probeV J P := by
    rw [hP, hE, ← hcard, show (S.card : ℝ) = ∑ _ ∈ S, (1 : ℝ) by simp,
      ← Finset.sum_sub_distrib]
    apply le_trans _ (probe_sum ..)
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hgap := abs_pairing_sub_le (b.velPos (Herm.square (e j)))
      ((g.line (v j) (x j)).tangent p) (J.tangent p)
    have h1 : 1 ≤ pairing ((g.line (v j) (x j)).tangent p) (J.tangent p) := by
      rw [← Tits.tpair_eq, hJ]
      exact (g.nest_line_index v hx j).trans (Tits.pairing_le_tpair ..)
    rw [b.probeV_eq,
      show Real.sqrt n = dist (J.tangent p) 0 by rw [← hjsq, Real.sqrt_sq dist_nonneg]]
    linarith [(abs_le.mp hgap).1]
  rw [b.probeV_eq, pairing_comm _ (τ.tangent p)]
  apply (abs_pairing_sub_le ..).trans
  rw [b.dist_velPos_zero, hH, mul_one]
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_eq, ← pairing_self, pairing_coneAdd_self, pairing_self, hjsq, pairing_self,
    b.dist_velPos_zero, norm_neg, hnorm, Tits.tangent_speed, hn,
    pairing_comm _ (b.velPos (-P)), ← b.probeV_eq]
  have hadd := pairing_coneAdd_ge (J.tangent p) (b.velPos (-P)) (τ.tangent p)
  rw [pairing_comm (J.tangent p), ← Tits.tpair_eq, ← b.probeV_eq] at hadd
  linarith [b.probeV_neg J P]

lemma transfer_response (v : Fin n → M) (w : M) (i : Fin n)
    (hdim : n ≤ Fintype.card ι)
    (hnest : ∀ x, LinearIndependent ℂ x →
      ∃ τ : Tits X, dist τ 0 = 1 ∧
        (∀ H, τ.tpair (b.plus H) p = (g.line w (x i)).tpair (b.plus H) p) ∧
        1 ≤ τ.tpair (g.ep v x) p)
    {u : Vec ι} (hu : ‖u‖ = 1) (h : ∀ j, j ≠ i → g.TraceGoal (v j) u) :
    g.response w u = g.response (v i) u := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin n → Vec ι, Orthonormal ℂ e := by
    obtain ⟨f⟩ : Nonempty (Fin n ↪ ι) :=
      Function.Embedding.nonempty_of_card_le (by simpa)
    exact ⟨_, (EuclideanSpace.basisFun ι ℂ).orthonormal.comp f f.injective⟩
  have hi := he.norm_eq_one i
  let S := Finset.univ.erase i
  let H := Herm.square (e i)
  suffices hv : ∀ t : ℝ, b.probeV (g.line w (Real.exp t • e i)) H =
      b.probeV (g.line (v i) (Real.exp t • e i)) H by
    funext s
    have eq := incr_eq (g.radial w).continuous (g.radial (v i)).continuous
      (fun t ↦ ⟨_, g.radial_derive_l w hi t, hv t ▸ g.radial_derive_l (v i) hi t⟩) 0 s
    rw [g.radial_eq w hu, g.radial_eq (v i) hu, stroke_zero, stroke_zero, sub_zero, sub_zero] at eq
    exact congrArg (· - s) eq
  intro t
  let x (r : ℝ) (j) := Real.exp (if j = i then t else r) • e j
  let E (r : ℝ) := ∑ j ∈ S, dist (b.velPos (Herm.square (e j)))
    ((g.line (v j) (x r j)).tangent p) * Real.sqrt n
  have ht : Tendsto E atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _ ∈ S, (0 : ℝ) * Real.sqrt n by simp]
    refine tendsto_finsetSum _ (fun j hj ↦ Tendsto.mul_const _ ?_)
    have hji := (Finset.mem_erase.mp hj).1
    apply (g.tangent_asymp (v j) (he.norm_eq_one j) (g.radial_trace _ hu (h j hji))).congr'
    exact .of_forall (fun r ↦ by dsimp only [x]; rw [ite_eq_right hji, dist_comm])
  have ht' : Tendsto (fun r ↦ 2 * Real.sqrt (2 * E r)) atTop (𝓝 0) := by
    simpa using (ht.const_mul 2).sqrt.const_mul 2
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto ht' (.of_forall (fun r ↦ ?_))
  have hx : LinearIndependent ℂ (x r) := by
    let c (j : Fin n) : ℂˣ :=
      Units.mk0 (Real.exp (if j = i then t else r) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have : x r = c • e := by
      funext j
      exact (Complex.coe_smul _ _).symm
    rw [this]
    exact he.linearIndependent.units_smul c
  have ho (z : M) (j : Fin n) (hj : j ∈ S) :
      0 ≤ b.probeV (g.line z (x r i)) (-Herm.square (e j)) := by
    have horth : ⟪x r i, e j⟫_ℂ = 0 := by
      dsimp only [x]
      rw [← Complex.coe_smul, inner_smul_left,
        he.inner_eq_zero (Finset.mem_erase.mp hj).1.symm, mul_zero]
    simpa using g.square_nullV_line z (hx.ne_zero i) horth (-1)
  obtain ⟨τ, hn, hprobe, ha⟩ := hnest _ hx
  have hp (K) : b.probeV τ K = b.probeV (g.line w (x r i)) K := hprobe K
  have hnH : ‖H‖ = 1 := by unfold H; rw [Herm.norm_square, hi, _root_.one_pow]
  have hs := g.subtract (v := v) i H hnH he hx S rfl _ rfl _ rfl (E r) rfl
  have ht := hs τ hn ha (by intro j hj; rw [hp]; exact ho w j hj)
  have hi' := hs _ (g.line_dist0 (v i) (hx.ne_zero i))
    ((g.nest_line_index v hx i).trans (Tits.pairing_le_tpair ..)) (ho _)
  rw [hp] at ht
  rw [show Real.exp t • e i = x r i by simp [x], two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_comm ..).le.trans ht) hi')

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph
