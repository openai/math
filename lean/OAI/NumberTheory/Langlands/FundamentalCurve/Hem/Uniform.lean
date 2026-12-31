module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Record
public import Mathlib.Topology.DenseEmbedding
import OAI.NumberTheory.Langlands.PPTerm.CostTopology
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound

/-! Equicontinuity for normalized trial lengths, and extension across
any dense embedding. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Watch Filter Topology
open scoped unitInterval

private lemma extend {A W E : Type*}
    [TopologicalSpace A] [TopologicalSpace W] [TopologicalSpace E]
    {j : A → W} (h : IsDenseInducing j)
    (g : A × E → ℝ) (err : E × E → ℝ)
    (bound : ∀ a x y, dist (g (a, x)) (g (a, y)) ≤ err (x, y))
    (ct : Continuous err) (zero : ∀ x, err (x, x) = 0)
    {s : Set E} (dense : Dense s)
    (limits : ∀ w x, x ∈ s → ∃ z, Tendsto (fun a => g (a, x)) (comap j (𝓝 w)) (𝓝 z)) :
    ∃ f : W × E → ℝ, Continuous f ∧
      ∀ w x, Tendsto (fun a => g (a, x)) (comap j (𝓝 w)) (𝓝 (f (w, x))) := by
  have hj : IsDenseInducing (Prod.map j (@id E)) := h.prodMap ⟨.id, denseRange_id⟩
  have joint (p : W × E) : ∃ z, Tendsto g (comap (Prod.map j id) (𝓝 p)) (𝓝 z) := by
    rcases p with ⟨w, x⟩
    let l := comap (Prod.map j id) (𝓝 (w, x))
    have t : Tendsto (Prod.map j id) l (𝓝 (w, x)) := tendsto_comap
    have : l.NeBot := hj.comap_nhds_neBot _
    refine (cauchy_iff_exists_le_nhds (l := l.map g)).mp
      (Metric.cauchy_iff.mpr ⟨by infer_instance, fun ε hε => ?_⟩)
    let δ := ε / 2 / 2
    have hd : 0 < δ := half_pos (half_pos hε)
    obtain ⟨y, hy, small⟩ := dense.exists_mem_open (U := {y | err (x, y) < δ})
      (isOpen_lt (ct.comp (continuous_const.prodMk continuous_id)) continuous_const)
      ⟨x, (zero x).trans_lt hd⟩
    obtain ⟨z, hz⟩ := limits w y hy
    refine ⟨Metric.ball z (ε / 2), ?_, fun _ u _ v =>
      (dist_triangle_right ..).trans_lt ((add_lt_add u v).trans_eq (add_halves _))⟩
    have fst : Tendsto Prod.fst l (comap j (𝓝 w)) := tendsto_comap_iff.mpr t.fst_nhds
    have small' : Tendsto (fun p => err (p.2, y)) l (𝓝 (err (x, y))) :=
      (ct.tendsto _).comp (t.snd_nhds.prodMk_nhds tendsto_const_nhds)
    change ∀ᶠ p in l, dist (g p) z < ε / 2
    filter_upwards [small'.eventually (gt_mem_nhds small),
      (hz.comp fst).eventually (Metric.ball_mem_nhds _ hd)] with p hp hp'
    exact (dist_triangle ..).trans_lt
      ((add_lt_add ((bound p.1 _ _).trans_lt hp) hp').trans_eq (add_halves _))
  refine ⟨hj.extend g, hj.continuous_extend joint, fun w x => ?_⟩
  obtain ⟨z, hz⟩ := joint (w, x)
  rw [hj.extend_eq_of_tendsto hz]
  exact hz.comp (f := fun a => (a, x))
    (tendsto_comap_iff.mpr (tendsto_comap.prodMk_nhds tendsto_const_nhds))

variable {R S : Arith} {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}
  (F : AF C R.B) (t : PPTrial V J X)

private noncomputable def error (x y : Inputs F V × (J → I)) : ℝ :=
  t.cost (fun {Y} => Sum.elim (fun i => dist (x.1 Y i) (y.1 Y i))
    (fun j => |(x.2 j : ℝ) - y.2 j| * R.rank (R.gen (F Y))))

private lemma zero (x) : error F t x x = 0 := by
  refine (t.cost_congr (w' := fun _ => 0) ?_).trans t.cost_zero
  rintro _ (i | j)
  · exact dist_self _
  · dsimp
    rw [sub_self, abs_zero, zero_mul]

private lemma ct : Continuous (Function.uncurry (error F t)) := by
  apply PPTerm.continuous_cost
  rintro Y (i | j)
  · have h : Continuous fun x : Inputs F V × (J → I) => x.1 Y i :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
    exact (h.comp continuous_fst).dist (h.comp continuous_snd)
  · have h : Continuous fun x : Inputs F V × (J → I) => (x.2 j : ℝ) :=
      continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd)
    exact ((h.comp continuous_fst).sub (h.comp continuous_snd)).abs.mul continuous_const

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank] [∀ v : S.Place, v.canSpec.Good]

private lemma bound (q : Shot R S) (x y : Inputs F V × (J → I)) :
    dist (q.obs F t x.1 x.2) (q.obs F t y.1 y.2) ≤ error F t x y := by
  have h := q.duration_pos
  rw [Real.dist_eq, Shot.obs, Shot.obs, ← sub_div, abs_div, abs_of_pos h, div_le_iff₀ h, mul_comm]
  refine (q.r.e.abs_trialLen_sub_le ..).trans ?_
  rw [← Shot.duration, sub_self, abs_zero, zero_mul, zero_add, error,
    ← t.cost_post (q.duration * ·) (mul_zero _) (mul_add _)]
  refine le_of_eq (t.cost_congr ?_)
  rintro Y (i | j)
  · dsimp
    rw [max_eq_left h.le, q.r.isometry_sub.dist_eq]
  · dsimp
    rw [← mul_sub, ← mul_sub, ← mul_assoc, ← Shot.duration,
      abs_mul, abs_of_pos h, mul_assoc, ← q.r.rank (R.gen (F Y))]
    rfl

public theorem extend_obs [R.IsDense]
    {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    {j : A → W} (h : IsDenseInducing j) (q : A → Shot R S)
    (limits : ∀ w y μ, Rational F y →
      ∃ z, Tendsto (fun a => (q a).obs F t y μ) (comap j (𝓝 w)) (𝓝 z)) :
    ∃ f : W × (Inputs F V × (J → I)) → ℝ, Continuous f ∧
      ∀ w y μ, Tendsto (fun a => (q a).obs F t y μ) (comap j (𝓝 w)) (𝓝 (f (w, y, μ))) := by
  obtain ⟨_, c, g⟩ := extend (E := Inputs F V × (J → I)) h
    (fun p => (q p.1).obs F t p.2.1 p.2.2)
    (Function.uncurry (error F t)) (fun a => bound F t (q a)) (ct F t) (zero F t)
    ((dense_rational F).prod dense_univ) (fun w x k => limits w x.1 x.2 k.1)
  exact ⟨_, c, fun w y μ => g w (y, μ)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
