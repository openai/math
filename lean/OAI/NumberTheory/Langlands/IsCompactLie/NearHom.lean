module

public import OAI.NumberTheory.Langlands.CompactBasic
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Conjugacy of nearby homomorphisms

A compact Lie group has a bi-invariant compatible metric with a local
strict midpoint property. Hence two sufficiently close homomorphisms
(from an arbitrary group) admit a center good for conjugating one to
the other. We work with the matrix Euclidean metric of a unitary
realization. The midpoint of `a` and `a k²` is taken as `a k`, differing
from their arithmetic mean by a merely quadratic term.
-/

namespace OAI.NumberTheory.Langlands.IsCompactLie

open Filter Topology

section
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

private structure Radius (G : Type*) [MetricSpace G] [Group G] (δ : ℝ) : Prop where
  pos : 0 < δ
  closer {a b : G} : dist 1 a ≤ 2 * δ → dist 1 b ≤ 2 * δ → a ≠ b → ∃ c : G,
    ∀ x, dist 1 x ≤ δ → dist x c < max (dist x a) (dist x b)

private lemma closer {E} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y u v : E) (hy : ‖y‖ < 1) (hu : 0 < ‖u‖) (hv : ‖v‖ = ‖u‖)
    (hw : ‖v - u‖ ≤ ‖u‖ ^ 2) : ‖y‖ < max ‖y + u‖ ‖y - v‖ := by
  by_contra! h
  have ha := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp h).1 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) (max_le_iff.mp h).2 2
  rw [norm_add_sq_real] at ha
  rw [norm_sub_sq_real, hv] at hb
  exact lt_irrefl _ <| calc
    ‖u‖ ^ 2 ≤ ⟪y, v - u⟫ := by rw [inner_sub_right]; linarith
    _ ≤ ‖y‖ * ‖u‖ ^ 2 := (real_inner_le_norm ..).trans
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    _ < ‖u‖ ^ 2 := mul_lt_of_lt_one_left (sq_pos_of_pos hu) hy

section
variable {G : Type*} [Group G] [MetricSpace G]

open LieAlg in
private lemma roots [IsMatrixLie G] :
    ∀ᶠ z : G in 𝓝 1, ∃ k, k*k = z ∧ dist 1 k < (1/2 : ℝ) := by
  let r : ℝ := 1/2
  have h : Tendsto (fun z : G ↦ exp (r • log z)) (𝓝 1) (𝓝 1) := by
    simpa only [smul_zero, exp_zero, Function.comp_def] using continuous_exp.continuousAt.tendsto.comp
      (tendsto_log (G := G) |>.const_smul r)
  filter_upwards [eventually_exp_log, h.eventually (Metric.ball_mem_nhds _ (half_pos one_pos))]
    with z hz hzr
  exact ⟨_, by rw [← exp_add_smul, show r+r = 1 from add_halves _, one_smul, hz],
    (dist_comm ..).trans_lt hzr⟩

variable [IsIsometricSMul G G]

private lemma closer_group (S : MatLie.Emb G) (hρ : Isometry S.ρ) (a k x : G)
    (hk : 1 ≠ k) (hx : dist x (a*k) < 1) :
    dist x (a*k) < max (dist x a) (dist x (a*k*k)) := by
  let c := a*k
  let y := S.ρ x - S.ρ c
  let u := S.ρ c - S.ρ a
  let v := S.ρ (c*k) - S.ρ c
  have step (g : G) : ‖S.ρ (g*k) - S.ρ g‖ = dist k 1 := by
    rw [← dist_eq_norm, hρ.dist_eq,
      show dist k 1 = dist (g*k) (g*1) from (dist_mul_left ..).symm, mul_one]
  have hu : ‖u‖ = dist k 1 := step a
  have h : ‖y‖ < max ‖y + u‖ ‖y - v‖ := by
    apply closer
    · rwa [show ‖y‖ = dist x c by rw [← hρ.dist_eq, dist_eq_norm]]
    · rw [hu]; exact dist_pos.mpr hk.symm
    · exact (step c).trans hu.symm
    · have he : v = u * S.ρ k := by
        dsimp only [u, v, c]; rw [sub_mul, ← map_mul, ← map_mul]
      have hw : ‖S.ρ k - 1‖ = dist k 1 := by rw [← hρ.dist_eq, dist_eq_norm, map_one]
      rw [he, ← mul_sub_one, sq]
      exact (norm_mul_le ..).trans_eq (by rw [hw, hu])
  simpa only [y, v, u, sub_add_sub_cancel, sub_sub_sub_cancel_right,
    ← dist_eq_norm, hρ.dist_eq] using h

private lemma radius_group [IsMatrixLie G] (S : MatLie.Emb G) (hρ : Isometry S.ρ) :
    ∃ δ, Radius G δ := by
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp (roots (G := G))
  let δ := min r 1 / 6
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, fun {a b} ha hb hab ↦ ?_⟩
  have hδr : 4 * δ < r := by unfold δ; linarith [min_le_left r 1]
  have hδ1 : 3 * δ ≤ 1/2 := by unfold δ; linarith [min_le_right r 1]
  obtain ⟨k, hk, hk'⟩ := hr' (show dist (a⁻¹ * b) 1 < r by
    rw [dist_comm, ← dist_mul_left a, mul_one, mul_inv_cancel_left]
    linarith [dist_triangle a 1 b, dist_comm a 1])
  have e : a*k*k = b := by rw [mul_assoc, hk, mul_inv_cancel_left]
  have hk1 : 1 ≠ k := by rintro rfl; simp only [mul_one] at e; exact hab e
  refine ⟨_, fun x hx ↦ e ▸ closer_group S hρ a k x hk1 ?_⟩
  have hak : dist a (a*k) < 1/2 := by simpa using (dist_mul_left a 1 k).trans_lt hk'
  linarith [dist_triangle4 x 1 a (a*k), dist_comm x 1]

end

private theorem metric_of_unitary {G : Type*} [Group G] [t : TopologicalSpace G]
    [IsMatrixLie G] (h : ∃ S : MatLie.Emb G, S.Unitary) :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧ IsIsometricSMul G G ∧
      IsIsometricSMul Gᵐᵒᵖ G ∧ ∃ δ, Radius G δ := by
  obtain ⟨S, hS⟩ := h
  let : MetricSpace G := S.embedding.comapMetricSpace S.ρ
  have hρ : Isometry S.ρ := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hl : IsIsometricSMul G G := by
    refine ⟨fun u ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
    change dist (u*x) (u*y) = _
    rw [← hρ.dist_eq, ← hρ.dist_eq x, map_mul, map_mul, dist_eq_norm,
      ← mul_sub, Matrix.frobenius_norm_unitary_mul (hS _), dist_eq_norm]
  refine ⟨inferInstance, rfl, hl, ?_, radius_group S hρ⟩
  refine ⟨fun u ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  change dist (x*u.unop) (y*u.unop) = _
  rw [← hρ.dist_eq, ← hρ.dist_eq x, map_mul, map_mul, dist_eq_norm,
    ← sub_mul, Matrix.frobenius_norm_mul_unitary _ (hS _), dist_eq_norm]

end

section
open Set

variable {G : Type*} [Group G] [MetricSpace G] [CompactSpace G]

private lemma center {δ : ℝ} (hr : Radius G δ) (s : Set G) (h1 : 1 ∈ s)
    {ε} (he : ε ≤ δ) (h : ∀ x ∈ s, dist 1 x ≤ ε) :
    ∃ r ≤ ε, ∃! c, ∀ x ∈ s, dist x c ≤ r := by
  have hn : (closure s).Nonempty := ⟨_, subset_closure h1⟩
  have hc : IsCompact (closure s) := isClosed_closure.isCompact
  let score (c : G) := sSup ((fun x => dist x c) '' closure s)

  have hs : Continuous score := hc.continuous_sSup (continuous_snd.dist continuous_fst)
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hs.continuousOn
  have ext (b t) (h : ∀ x ∈ s, dist x b ≤ t) : ∀ x ∈ closure s, dist x b ≤ t :=
    fun _ hx ↦ closure_minimal (t := {x | dist x b ≤ t}) (fun x ↦ h x)
      (isClosed_le (continuous_id.dist continuous_const) continuous_const) hx
  have hext := ext 1 ε (fun x hx ↦ (dist_comm ..).trans_le (h x hx))
  have hle : score a ≤ ε :=
    (ha (mem_univ 1)).trans (csSup_le (hn.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hext _ hx))
  have hbound (x) (hx : x ∈ closure s) : dist x a ≤ score a :=
    le_csSup (hc.image (continuous_id.dist continuous_const)).bddAbove (mem_image_of_mem _ hx)
  refine ⟨_, hle, a, fun x hx ↦ hbound x (subset_closure hx), ?_⟩
  intro b hb
  by_contra hne
  have hδ : score a ≤ 2 * δ := by linarith [hr.pos]
  obtain ⟨c, hc'⟩ := hr.closer ((hb 1 h1).trans hδ)
    ((hbound _ (subset_closure h1)).trans hδ) hne
  obtain ⟨x, hx, hc₁, _⟩ := hc.exists_sSup_image_eq_and_ge hn (f := fun x ↦ dist x c)
    (continuous_id.dist continuous_const).continuousOn
  exact (hc' x ((dist_comm ..).trans_le ((hext x hx).trans he))).not_ge <|
    (max_le (ext b _ hb x hx) (hbound x hx)).trans ((ha (mem_univ c)).trans hc₁.le)


universe u

private lemma conj_metric [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G]
    {δ} (hr : Radius G δ) {S : Set G} (hS : S ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1 : G), ∀ {H : Type u} [Group H] (f g : H →* G),
      (∀ x, f x * (g x)⁻¹ ∈ U) → ∃ c ∈ S, ∀ x, f x = c * g x * c⁻¹ := by
  obtain ⟨ε, he, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  refine ⟨_, Metric.closedBall_mem_nhds _ (lt_min hr.pos he), ?_⟩
  intro H _ f g h
  let s := range (fun x ↦ f x * (g x)⁻¹)
  have h1 : 1 ∈ s := ⟨1, by simp⟩
  obtain ⟨r, hr, c, hc, uniq⟩ := center hr s h1 (min_le_left δ ε) (by
    rintro _ ⟨x,rfl⟩; rw [dist_comm]; exact h x)
  refine ⟨c, hε ?_, fun x ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_comm]
    exact (hc _ h1).trans (hr.trans (min_le_right ..))
  · suffices hx : f x * c * (g x)⁻¹ = c by
      conv_rhs => lhs; lhs; rw [← hx]
      rw [inv_mul_cancel_right, mul_inv_cancel_right]
    apply uniq
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z, y = x*z := ⟨_, (mul_inv_cancel_left x y).symm⟩

    dsimp only
    rw [map_mul, map_mul, mul_inv_rev, ← mul_assoc, dist_mul_right, mul_assoc, dist_mul_left]
    exact hc _ ⟨z,rfl⟩

end

universe v

private theorem conj_unitary {G : Type*} [Group G] [t : TopologicalSpace G]
    [CompactSpace G] [IsMatrixLie G]
    (h : ∃ S : MatLie.Emb G, S.Unitary)
    {S : Set G} (hS : S ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1 : G), ∀ {H : Type v} [Group H] (f g : H →* G),
      (∀ x, f x * (g x)⁻¹ ∈ U) → ∃ c ∈ S, ∀ x, f x = c * g x * c⁻¹ := by
  obtain ⟨m, rfl, _, _, δ, hr⟩ := metric_of_unitary h
  exact conj_metric hr hS


/-- Sufficiently close group homomorphisms are conjugate, with small conjugator. -/
public theorem nearby_conjugate {G : Type*} [Group G] [TopologicalSpace G]
    [IsCompactLie G] {S : Set G} (hS : S ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1 : G), ∀ {H : Type v} [Group H] (f g : H →* G),
      (∀ x, f x * (g x)⁻¹ ∈ U) → ∃ c ∈ S, ∀ x, f x = c * g x * c⁻¹ := by
  exact conj_unitary (unitary_embedding G) hS

end OAI.NumberTheory.Langlands.IsCompactLie
