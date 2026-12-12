module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Complex.AbsMax

/-!
# Analyticity via lines

Boost SCV by supplying automatic continuity if we allow all lines.

A countable covering by linewise closed sets includes a member with
interior, by induction using Baire in the last coordinate. This gives
ε-control on a little tube of lines through our point. Apply the
maximum principle on translated lines to fill a neighborhood.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs

open Filter Topology Metric Set Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma box {ι : Type*} [Finite ι] (v : ι → E)
    (A : ℕ → Set E) (cover : ∀ x, ∃ n, x ∈ A n)
    (closed : ∀ n x y, IsClosed {t : ℂ | x + t • y ∈ A n})
    (s : Finset ι) (x : E) :
    ∃ n a, ∀ᶠ u : ι → ℂ in 𝓝 a, x + ∑ j ∈ s, u j • v j ∈ A n := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    obtain ⟨n,h⟩ := cover x
    exact ⟨n,0,Eventually.of_forall fun _ => by simpa⟩
  | @insert i s hi ih =>
    obtain ⟨b,c,e,basis⟩ := TopologicalSpace.exists_countable_basis (ι → ℂ)
    have := c.to_subtype
    let V (p : ℕ × b) := {t : ℂ | ∀ u ∈ p.2.val, x + t • v i + ∑ j ∈ s, u j • v j ∈ A p.1}
    have cl (p) : IsClosed (V p) := by
      simp only [V, ofPred_forall]
      refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
      simp_rw [add_right_comm x _ (∑ j ∈ s, u j • v j)]
      exact closed ..
    have union : ⋃ p, V p = univ := by
      apply eq_univ_of_forall
      intro t
      obtain ⟨n,a,h⟩ := ih (x + t • v i)
      obtain ⟨W,m,-,l⟩ := basis.mem_nhds_iff.mp h
      exact mem_iUnion.mpr ⟨(n,⟨W,m⟩),fun _ h => l h⟩
    obtain ⟨⟨n,W,m⟩,t,ht⟩ := nonempty_interior_of_iUnion_of_closed cl union
    have : W ≠ ∅ := by rintro rfl; exact e m
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr this
    let d : ι → ℂ := Pi.single i (t - a i)
    refine ⟨n,a + d,?_⟩
    have one : Tendsto (fun u => u - d) (𝓝 (a + d)) (𝓝 a) := by
      have : ContinuousAt (fun u => u-d) (a+d) := by fun_prop
      simpa [ContinuousAt] using this
    have two : Tendsto (fun u => u i) (𝓝 (a+d)) (𝓝 t) := by
      simpa [ContinuousAt,d] using (continuous_apply i).continuousAt (x := a+d)
    filter_upwards [one ((basis.isOpen m).mem_nhds ha), two (mem_interior_iff_mem_nhds.mp ht)] with
      u hu (h : u i ∈ V _)
    have eq : ∑ j ∈ s, (u-d) j • v j = ∑ j ∈ s, u j • v j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [d,show j ≠ i by rintro rfl; exact hi hj]
    rw [Finset.sum_insert hi, ← eq, ← add_assoc]
    exact h _ hu

variable [FiniteDimensional ℂ E] {f : E → F} {U : Set E} {x : E}

public theorem baire (A : ℕ → Set E) (cover : ∀ x, ∃ n, x ∈ A n)
    (closed : ∀ n x y, IsClosed {t : ℂ | x + t • y ∈ A n}) :
    ∃ n x, A n ∈ 𝓝 x := by
  let b := finBasis ℂ E
  obtain ⟨n,a,h⟩ := box b A cover closed Finset.univ 0
  obtain ⟨x,rfl⟩ := b.equivFun.surjective a
  refine ⟨n,x,?_⟩
  filter_upwards [b.equivFun.toContinuousLinearEquiv.continuous.continuousAt h] with y hy
  change 0 + ∑ i, b.repr y i • b i ∈ A n at hy
  rwa [zero_add,b.sum_repr] at hy

omit [FiniteDimensional ℂ E] in
lemma shift (d : ∀ y ∈ U, ∀ v, LineDifferentiableAt ℂ f y v)
    (a v) (t : ℂ) (m : a + t • v ∈ U) :
    DifferentiableAt ℂ (fun z : ℂ => f (a + z • v)) t := by
  have h := d _ m v
  rw [LineDifferentiableAt, ← sub_self t] at h
  simpa [Function.comp_def,add_assoc, ← add_smul] using
    h.comp (f := fun z => z - t) t (show DifferentiableAt ℂ (fun z => z - t) t by fun_prop)

lemma continuous (o : IsOpen U) (d : ∀ y ∈ U, ∀ v, LineDifferentiableAt ℂ f y v)
    (m : x ∈ U) : ContinuousAt f x := by
  refine nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  let B := closedBall (f x) ε
  let R (n : ℕ) := 1 / (n + 1 : ℝ)
  let A n := {v | ∀ z ∈ ball (0 : ℂ) (R n), x + z • v ∈ U → f (x + z • v) ∈ B}
  have cover v : ∃ n, v ∈ A n := by
    have c := (shift d x v 0 (by simpa)).continuousAt
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (c (show B ∈ _ by
      simpa using closedBall_mem_nhds (f x) hε))
    obtain ⟨n,l⟩ := exists_nat_one_div_lt hr
    exact ⟨n,fun z hz _ => h (ball_subset_ball l.le hz)⟩
  have closed (n) (a v) : IsClosed {t : ℂ | a + t • v ∈ A n} := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht => ?_)
    simp only [A,mem_compl_iff,mem_ofPred_eq,not_forall] at ht
    obtain ⟨z,r,h,e⟩ := ht
    have cf : ContinuousAt (fun u : ℂ => f (x + z • (a + u • v))) t := by
      have eq (u : ℂ) : x + z • (a + u • v) = (x + z • a) + u • (z • v) := by
        rw [smul_add,smul_comm z u,add_assoc]
      simp_rw [eq] at h ⊢
      exact (shift d _ _ _ h).continuousAt
    have c : ContinuousAt (fun u : ℂ => x + z • (a + u • v)) t := by fun_prop
    filter_upwards [cf (isClosed_closedBall.isOpen_compl.mem_nhds e),c (o.mem_nhds h)]
      with w hw g
    exact fun hw' => hw (hw' z r g)
  obtain ⟨n,v,set⟩ := baire A cover closed
  obtain ⟨δ,p,tube⟩ := Metric.mem_nhds_iff.mp set
  have c : ContinuousAt (fun y : E × ℂ => y.1 + y.2 • v) (x,0) := by fun_prop
  obtain ⟨V,mV,W,mW,l⟩ := mem_nhds_prod_iff.mp (c (o.mem_nhds (by simpa)))
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem mW (ball_mem_nhds (0 : ℂ) (show 0 < R n by unfold R; positivity)))
  filter_upwards [mV,ball_mem_nhds x (mul_pos pr p)] with y hy small
  have g (z) (hz : z ∈ closedBall (0 : ℂ) r) : y + z • v ∈ U :=
    l (a := (y,z)) ⟨hy,(sub hz).1⟩
  have hd : DiffContOnCl ℂ (fun z : ℂ => f (y + z • v) - f x) (ball 0 r) :=
    DifferentiableOn.diffContOnCl fun z hz =>
      (shift d y v z (g z (closure_ball_subset_closedBall hz))).differentiableWithinAt.sub_const _
  rw [mem_closedBall, dist_eq_norm, ← show y + (0 : ℂ) • v = y by simp]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_
    (subset_closure (mem_ball_self pr))
  rw [frontier_ball _ pr.ne']
  intro z hz
  have nz := ne_of_mem_sphere hz pr.ne'
  have a : z⁻¹ • (y-x) + v ∈ ball v δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,norm_inv,
        show ‖z‖ = r by simpa using hz, inv_mul_lt_iff₀ pr, ← dist_eq_norm]
    exact small
  have h := tube a z (sub (sphere_subset_closedBall hz)).2
  rw [smul_add,smul_inv_smul₀ nz, ← add_assoc,add_sub_cancel] at h
  exact (mem_closedBall_iff_norm.mp (h (g z (sphere_subset_closedBall hz))))

public theorem analytic [CompleteSpace F]
    (h : ∀ᶠ y in 𝓝 x, ∀ v, LineDifferentiableAt ℂ f y v) : AnalyticAt ℂ f x := by
  obtain ⟨U,d,o,m⟩ := _root_.mem_nhds_iff.mp h
  exact Analytic.analyticAt_of_lines ((o.eventually_mem m).mono
    fun _ a => ⟨continuous o (fun _ b => d b) a, d a⟩)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.Hartogs
