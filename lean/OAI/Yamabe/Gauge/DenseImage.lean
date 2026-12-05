module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace OAI

public section

/-!
Smoothing device: a dense linear space is met frequently whenever the derivative
is lower semi-Fredholm. We add smooth cokernel columns and exploit the submersion theorem.
-/

open Filter Topology

namespace Yamabe.Gauge.Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finitely many smooth columns spanning the cokernel. -/
theorem exists_columns (S U : Submodule ℝ F) (hS : Dense (S : Set F))
    (hc : IsClosed (U : Set F))
    (hf : FiniteDimensional ℝ (F ⧸ U)) :
    ∃ K : Submodule ℝ F, K ≤ S ∧ FiniteDimensional ℝ K ∧
      ∀ y : F, ∃ k : K, y - k.val ∈ U := by
  -- S maps onto the cokernel by density and finite dimensionality
  let q := U.mkQL
  let A := q.toLinearMap.comp S.subtype
  have : IsClosed (U : Set F) := hc
  have hA : A.range = ⊤ := by
    have h : IsClosed (q ⁻¹' (A.range : Set _)) :=
      A.range.closed_of_finiteDimensional.preimage q.continuous
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨y, hy⟩ := U.mkQ_surjective z
    change q y = z at hy
    rw [← hy]
    refine closure_minimal ?_ h (hS y)
    exact fun a ha ↦ ⟨⟨a, ha⟩, rfl⟩

  obtain ⟨b, hb⟩ := A.exists_rightInverse_of_surjective hA
  let R := (S.subtype.comp b).toContinuousLinearMap

  refine ⟨R.range, ?_, by infer_instance, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (b z).property
  intro y
  refine ⟨⟨R (q y), Set.mem_range_self _⟩, ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change q (y - R (q y)) = 0
  have hright : q (R (q y)) = q y := LinearMap.congr_fun hb (q y)
  rw [map_sub, hright, sub_self]

variable [CompleteSpace E] [CompleteSpace F]

/-- Any dense linear space meets the image of a strictly differentiable map
arbitrarily near a point with derivative having closed cofinite range. -/
theorem hits_smooth (S : Submodule ℝ F) (hS : Dense (S : Set F))
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hd : HasStrictFDerivAt f L x)
    (hc : IsClosed (L.range : Set F))
    (hf : FiniteDimensional ℝ (F ⧸ L.range)) :
    ∃ᶠ w in 𝓝 x, f w ∈ S := by
  obtain ⟨K, hk, hfK, hs⟩ := exists_columns S _ hS hc hf
  let R := K.subtypeL
  let x' : E × K := (x, 0)
  let g (p : E × K) := f p.1 + R p.2
  have hg : map g (𝓝 x') = 𝓝 (g x') := by
    refine HasStrictFDerivAt.map_nhds_eq_of_surj
      (HasStrictFDerivAt.add (hd.comp x' (ContinuousLinearMap.fst ℝ E K).hasStrictFDerivAt)
        (R.comp (ContinuousLinearMap.snd ℝ E K)).hasStrictFDerivAt) ?_
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨k, z, hz⟩ := hs y
    exact ⟨(z, k), (congrArg (· + k.val) hz).trans (sub_add_cancel _ _)⟩
  -- Hit S with g; since R is smooth-valued we are done
  have h : ∃ᶠ p in 𝓝 x', g p ∈ S := frequently_map.mp (hg.symm ▸
    (mem_closure_iff_frequently.mp (hS _)))
  have h' := h.mono (q := fun p => f p.1 ∈ S) (fun p hp =>
    (S.add_mem_iff_left (show R p.2 ∈ S from hk p.2.property)).mp hp)
  have h'' : ∃ᶠ z in map Prod.fst (𝓝 x'), f z ∈ S := frequently_map.mpr h'
  exact h''.filter_mono continuous_fst.continuousAt

private theorem lift_at_point {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    {g : X → Y} {x : X} (hop : map g (𝓝 x) = 𝓝 (g x)) :
    ∃ u : Y → X, Tendsto u (𝓝 (g x)) (𝓝 x) ∧ ∀ᶠ y in 𝓝 (g x), g (u y) = y := by
  classical
  have hx (y : Y) : ∃ z : X, y ∈ Set.range g →
      g z = y ∧ ∀ w, g w = y → dist z x ≤ dist w x + dist y (g x) := by
    by_cases hy : y ∈ Set.range g
    · by_cases he : y = g x
      · exact ⟨x, by simp [he, dist_nonneg]⟩
      let s := {z | g z = y}
      have hs : s.Nonempty := hy
      obtain ⟨z, hz, h⟩ := (Metric.infDist_lt_iff hs).mp
        (lt_add_of_pos_right _ (dist_pos.mpr he))
      refine ⟨z, fun _ => ⟨hz, fun w hw => ?_⟩⟩
      rw [dist_comm z, dist_comm w]
      exact h.le.trans (add_le_add_left
        (Metric.infDist_le_dist_of_mem (show w ∈ s from hw)) _)
    · exact ⟨x, by simp [hy]⟩
  choose u hu using hx
  refine ⟨u, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    have ha := Metric.ball_mem_nhds x (half_pos hε)
    have hb : g '' Metric.ball x (ε/2) ∈ 𝓝 (g x) := hop ▸ image_mem_map ha
    filter_upwards [hb, Metric.ball_mem_nhds (g x) (half_pos hε)]
    rintro _ ⟨w, hw, rfl⟩ hy
    exact lt_of_le_of_lt ((hu (g w) (Set.mem_range_self _)).2 w rfl)
      ((add_lt_add hw hy).trans_eq (add_halves ε))
  · rw [← hop, eventually_map]
    exact .of_forall fun w => (hu _ (Set.mem_range_self _)).1

/-- Parametric smoothing: retain residual in a fixed finite-dimensional smooth
subspace as the external parameter varies. We only need continuity at one point. -/
theorem parametric_columns
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (S : Submodule ℝ F) (hS : Dense (S : Set F))
    {f : P × E → F} {tupleHomotopy : P × E →L[ℝ] F} {p : P} {x : E}
    (hd : HasStrictFDerivAt f tupleHomotopy (p, x)) (L : E →L[ℝ] F)
    (hL : ∀ z, tupleHomotopy (0, z) = L z)
    (hc : IsClosed (L.range : Set F))
    (hf : FiniteDimensional ℝ (F ⧸ L.range)) :
    ∃ (K : Submodule ℝ F) (v : P → E), K ≤ S ∧ FiniteDimensional ℝ K ∧
      Tendsto v (𝓝 p) (𝓝 x) ∧
      ∀ᶠ q in 𝓝 p, f (q, v q) - f (p, x) ∈ K := by
  obtain ⟨K, hk, hfK, hs⟩ := exists_columns S _ hS hc hf
  let x' : (P × E) × K := ((p, x), 0)
  let g (z : (P × E) × K) := (z.1.1, f z.1 + z.2.val)
  let l := (ContinuousLinearMap.fst ℝ P E).comp (ContinuousLinearMap.fst ℝ _ K)
  have hop : map g (𝓝 x') = 𝓝 (g x') := by
    refine HasStrictFDerivAt.map_nhds_eq_of_surj
      (l.hasStrictFDerivAt.prodMk
        (HasStrictFDerivAt.add (hd.comp x' (ContinuousLinearMap.fst ℝ (P × E) K).hasStrictFDerivAt)
        (K.subtypeL.comp (ContinuousLinearMap.snd ℝ (P × E) K)).hasStrictFDerivAt)) ?_

    rw [LinearMap.range_eq_top]
    rintro ⟨q, y⟩
    obtain ⟨k, z, hz⟩ := hs (y - tupleHomotopy (q, 0))
    refine ⟨((q, z), k), Prod.ext rfl ?_⟩
    change tupleHomotopy (q, z) + k.val = y
    change L z = _ at hz
    rw [show (q, z) = (q, (0 : E)) + ((0:P), z) by simp, map_add, hL, hz]
    abel
  obtain ⟨u, hu, hinv⟩ := lift_at_point hop
  let inp (q : P) := (q, f (p, x))
  have hto : Tendsto inp (𝓝 p) (𝓝 (g x')) := by
    rw [show g x' = inp p by simp [g, x', inp]]
    exact tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨K, fun q => (u (inp q)).1.2, hk, hfK,
    ((continuous_snd.comp continuous_fst).tendsto x').comp (hu.comp hto), ?_⟩
  filter_upwards [hto.eventually hinv] with q hq
  let w := u (inp q)
  have hw : (q, w.1.2) = w.1 :=
    Prod.ext (congrArg Prod.fst hq).symm rfl
  have hw' : f w.1 + w.2.val = f (p, x) := congrArg Prod.snd hq
  change f (q, w.1.2) - f (p, x) ∈ K
  rw [hw, ← hw', sub_add_cancel_left]
  exact K.neg_mem w.2.property

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem fredholm_estimate (L : E →L[ℝ] F)
    (hc : IsClosed (L.range : Set F)) (hk : FiniteDimensional ℝ L.ker)
    (w : E →L[ℝ] W) (hw : Function.Injective w) :
    ∃ C > 0, ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖w x‖) := by
  have : CompleteSpace L.range := hc.completeSpace_coe
  obtain ⟨A, hA, ha⟩ := L.rangeRestrict.exists_preimage_norm_le
    (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
  let R := w.comp L.ker.subtypeL
  obtain ⟨B, hB, hb⟩ := R.rangeRestrict.exists_preimage_norm_le
    (by rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩)
  have hker (x : L.ker) : ‖x.val‖ ≤ B * ‖w x.val‖ := by
    obtain ⟨z, hz, hz'⟩ := hb (R.rangeRestrict x)
    have hzv : z.val = x.val := hw (congrArg Subtype.val hz)
    rwa [Subtype.ext hzv] at hz'
  refine ⟨max ((1 + B * ‖w‖) * A) B, lt_of_lt_of_le hB (le_max_right ..), ?_⟩
  intro x
  obtain ⟨y, hy, hy'⟩ := ha (L.rangeRestrict x)
  change ‖y‖ ≤ A * ‖L x‖ at hy'
  have hLy : L y = L x := congrArg Subtype.val hy

  calc
    ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add _ _
    _ ≤ B * ‖w (x - y)‖ + A * ‖L x‖ :=
      add_le_add (hker ⟨x-y, by change L _ = 0; rw [map_sub, hLy, sub_self]⟩) hy'
    _ ≤ B * (‖w x‖ + ‖w‖ * (A * ‖L x‖)) + A * ‖L x‖ := by
      rw [map_sub]
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hB.le
      exact (norm_sub_le ..).trans (by gcongr; exact (w.le_opNorm y).trans (by gcongr))
    _ = ((1 + B * ‖w‖) * A) * ‖L x‖ + B * ‖w x‖ := by ring
    _ ≤ _ := by rw [mul_add]; gcongr <;> simp

/-- Upgrade convergence in a weaker control norm when images under a continuous
upper semi-Fredholm operator family converge. -/
theorem converge_strong (L : E →L[ℝ] F)
    (hc : IsClosed (L.range : Set F)) (hk : FiniteDimensional ℝ L.ker)
    (w : E →L[ℝ] W) (hw : Function.Injective w)
    {ι : Type*} {l : Filter ι} {M : ι → E →L[ℝ] F}
    {x : ι → E} {x₀ : E}
    (hM : Tendsto M l (𝓝 L))
    (he : Tendsto (fun i => M i (x i)) l (𝓝 (L x₀)))
    (hweak : Tendsto (fun i => w (x i)) l (𝓝 (w x₀))) :
    Tendsto x l (𝓝 x₀) := by
  obtain ⟨C, hC, hest⟩ := fredholm_estimate L hc hk w hw
  have hmx : Tendsto (fun i => M i x₀) l (𝓝 (L x₀)) :=
    ((ContinuousLinearMap.apply ℝ F x₀).continuous.tendsto _).comp hM
  have hbound : Tendsto (fun i =>
      (2 * C) * (‖M i (x i - x₀)‖ + ‖w (x i - x₀)‖)) l (𝓝 0) := by
    simpa [map_sub] using (((he.sub hmx).norm.add
      (hweak.sub (tendsto_const_nhds (x := w x₀))).norm).const_mul (2 * C))
  suffices h : Tendsto (fun i => x i - x₀) l (𝓝 0) by
    simpa using (h.add (tendsto_const_nhds (x := x₀)))

  refine squeeze_zero_norm' ?_ hbound
  have hsmall : Tendsto (fun i => C * ‖L - M i‖) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := L)).sub hM).norm.const_mul C)
  filter_upwards [hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with i hi
  change C * ‖L - M i‖ < 1 / 2 at hi
  generalize x i - x₀ = y
  have h : ‖L y‖ ≤ ‖L - M i‖ * ‖y‖ + ‖M i y‖ :=
    (norm_le_norm_sub_add (L y) (M i y)).trans
      (add_le_add_left ((L - M i).le_opNorm _) _)
  linarith only [hest y, mul_le_mul_of_nonneg_left h hC.le,
    mul_le_mul_of_nonneg_right hi.le (norm_nonneg y)]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Lift convergence if the weak images vary in a finite-dimensional direction. -/
theorem finite_lift {ι : Type*} {l : Filter ι}
    (w : E →L[ℝ] F) (hw : Function.Injective w)
    (K : Submodule ℝ F) (hK : FiniteDimensional ℝ K)
    {y : ι → F} {y₀ : F}
    (hy : Tendsto y l (𝓝 y₀)) (hmem : ∀ᶠ i in l, y i - y₀ ∈ K)
    {x : ι → E} {x₀ : E}
    (hx : ∀ᶠ i in l, w (x i) = y i) (hx₀ : w x₀ = y₀) :
    Tendsto x l (𝓝 x₀) := by
  obtain ⟨v, hv⟩ := w.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hw)
  have hc : ContinuousOn v (K : Set F) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (v.comp K.subtype).continuous_of_finiteDimensional
  have hy' : Tendsto (fun i => y i - y₀) l (𝓝[K] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hy.sub_const y₀, hmem⟩
  have ht : Tendsto (fun i => v (y i - y₀)) l (𝓝 0) :=
    map_zero v ▸ ((hc 0 (K.zero_mem)).tendsto.comp hy')
  rw [← zero_add x₀]
  refine (ht.add_const x₀).congr' ?_
  filter_upwards [hx] with i hi
  rw [← hi, ← hx₀, ← map_sub]
  convert sub_add_cancel (x i) x₀ using 2
  exact LinearMap.congr_fun hv _

end Yamabe.Gauge.Regularity

end

end OAI
