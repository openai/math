module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Crossing a gap on a disc

For polynomials on a closed disc in a densely normed ultrametric,
algebraically closed field, a box constraint on finitely many
norms cannot pick out a proper nonempty subset if enlarging the
box slightly picks out no new points.

This is the disc-connectedness input in arithmetic interpolation
(Paper 8's eg-interpolation); no analytic points needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial IsUltrametricDist Set Filter Topology

section

variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K]

omit [IsUltrametricDist K] in
lemma norm_eval (P : K[X]) (x : K) :
    ‖P.eval x‖ = ‖P.leadingCoeff‖ * (P.roots.map (dist x)).prod := by
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots x]
  change normHom (_ : K) = _
  rw [map_mul, map_multiset_prod, Multiset.map_map]
  simp_rw [dist_eq_norm]
  rfl

private def radial (P : K[X]) (x : K) (r : ℝ) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun a => max r (dist x a)).prod

omit [IsUltrametricDist K] [IsAlgClosed K] in
private lemma radial_cont (P : K[X]) (x : K) : Continuous (radial P x) :=
  continuous_const.mul <|
    continuous_multiset_prod (f := fun a r => max r (dist x a))
      _ (fun _ _ => continuous_id.max continuous_const)

omit [IsUltrametricDist K] in
private lemma radial_zero (P : K[X]) (x : K) :
    radial P x 0 = ‖P.eval x‖ := by
  simp only [radial, max_eq_right dist_nonneg, norm_eval]

private lemma norm_eval_le_radial (P : K[X]) (x y : K) :
    ‖P.eval y‖ ≤ radial P x (dist y x) := by
  rw [norm_eval, radial]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => dist_nonneg)
    (fun a _ => IsUltrametricDist.dist_triangle_max y x a)

private lemma norm_eval_eq_radial (P : K[X]) (x y : K)
    (hy : ∀ a ∈ P.roots, dist y x ≠ dist x a) :
    ‖P.eval y‖ = radial P x (dist y x) := by
  rw [norm_eval, radial]
  congr 2
  exact Multiset.map_congr rfl (fun a ha => dist_eq_max_of_dist_ne_dist _ _ _ (hy a ha))

end

variable {K : Type} [DenselyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

private lemma exists_on_radial (P : K[X]) (x : K) {r : ℝ} (hr : 0 < r)
    {U : Set ℝ} (h : U ∈ 𝓝[<] r) :
    ∃ y, dist y x ∈ U ∧ ‖P.eval y‖ = radial P x (dist y x) := by
  have hreg : ∀ᶠ d in 𝓝[<] r, ∀ a ∈ {x | x ∈ P.roots}, d ≠ dist x a := by
    rw [eventually_all_finite P.roots.finite_toSet]
    intro a _
    by_cases e : r = dist x a
    · filter_upwards [self_mem_nhdsWithin] with d hd using ((show d < r from hd).trans_eq e).ne
    · exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds e)
  obtain ⟨l, hl, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inter_mem h hreg)
  obtain ⟨t, ht, ht'⟩ := DenselyNormedField.lt_norm_lt (α := K) _ _ (le_max_left ..)
    (max_lt hr hl)
  have hm := sub (show dist (t + x) x ∈ _ by
    simpa [dist_eq_norm] using And.intro ((le_max_right _ _).trans_lt ht) ht')
  exact ⟨_, hm.1, norm_eval_eq_radial _ _ _ hm.2⟩

/-- If on a disc a relaxed box constraint is just as good as a
strict one satisfied at the center, it holds on the whole disc. -/
lemma disk_gap {ι : Type} [Finite ι] (P : ι → K[X]) {l u : ι → ℝ} (hlu : ∀ i, l i < u i)
    {x : K} {R : ℝ} (hx : ∀ i, ‖(P i).eval x‖ ≤ l i)
    (gap : ∀ z, dist z x ≤ R → (∀ i, ‖(P i).eval z‖ < u i) → ∀ i, ‖(P i).eval z‖ ≤ l i)
    (y : K) (hy : dist y x ≤ R) :
    ∀ i, ‖(P i).eval y‖ ≤ l i := by
  by_contra! h
  obtain ⟨i, hi⟩ := h
  let U := {r | ∀ j, radial (P j) x r < u j}
  let V := {r | ∃ j, l j < radial (P j) x r}
  have hU : IsOpen U := by
    rw [show U = ⋂ j, {r | radial (P j) x r < u j} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (radial_cont ..) continuous_const
  have hV : IsOpen V := by
    rw [show V = ⋃ j, {r | l j < radial (P j) x r} by ext; simp [V]]
    exact isOpen_iUnion fun _ => isOpen_lt continuous_const (radial_cont ..)
  have lo (j : ι) : radial (P j) x 0 ≤ l j := by rw [radial_zero]; exact hx j
  have cover : Icc 0 R ⊆ U ∪ V := by
    intro r _
    by_cases e : r ∈ V
    · exact Or.inr e
    · simp only [V, mem_ofPred, not_exists, not_lt] at e
      exact Or.inl fun j => (e j).trans_lt (hlu j)
  obtain ⟨r, hr, hu, j, hj⟩ := isPreconnected_Icc U V hU hV cover
    ⟨0, left_mem_Icc.mpr (dist_nonneg.trans hy), fun j => (lo j).trans_lt (hlu j)⟩
    ⟨_, ⟨dist_nonneg, hy⟩, i, hi.trans_le (norm_eval_le_radial ..)⟩
  have hr' : 0 < r := hr.1.lt_of_ne fun e => (e ▸ lo j).not_gt hj
  obtain ⟨z, ⟨hz, hzU, hzV⟩, heq⟩ := exists_on_radial (P j) x hr' <|
    inter_mem self_mem_nhdsWithin <| mem_nhdsWithin_of_mem_nhds <|
    inter_mem (hU.mem_nhds hu)
      ((isOpen_lt continuous_const (radial_cont ..)).mem_nhds hj)
  have := gap z ((show dist z x < r from hz).le.trans hr.2)
    (fun i => (norm_eval_le_radial ..).trans_lt (hzU i)) j
  rw [heq] at this
  exact this.not_gt hzV

/-- If the norm of a polynomial mapping the open unit disc to itself
comes arbitrarily close to one, it maps onto. -/
lemma surj_disk (P : K[X]) (h : ‖P.eval 0‖ < 1)
    (near : ∀ b < (1 : ℝ), ∃ y : K, ‖y‖ < 1 ∧ b < ‖P.eval y‖)
    (x : K) (hx : ‖x‖ < 1) :
    ∃ y, ‖y‖ < 1 ∧ P.eval y = x := by
  obtain ⟨y, hy, hy'⟩ := near _ (max_lt h hx)
  let Q := P - C x
  have e (z : K) : Q.eval z = P.eval z - x := by simp [Q]
  by_contra! contra
  have e' : ‖Q.eval y‖ = ‖Q.eval 0‖ := by
    rw [norm_eval, norm_eval]
    congr 2
    refine Multiset.map_congr rfl ?_
    intro z hz
    have hn : 1 ≤ ‖z‖ := by
      by_contra! hlt
      exact contra z hlt (sub_eq_zero.mp ((e z).symm.trans (isRoot_of_mem_roots hz)))
    have hyz : dist y 0 < dist 0 z := by simpa using hy.trans_le hn
    exact (dist_eq_max_of_dist_ne_dist _ _ _ hyz.ne).trans (max_eq_right hyz.le)
  apply hy'.not_ge
  have nat (z : K) : dist (P.eval z) x = ‖Q.eval z‖ := by rw [e, dist_eq_norm]
  rw [← dist_zero_right, ← dist_zero_right, ← dist_zero_right x]
  refine (IsUltrametricDist.dist_triangle_max _ x _).trans ?_
  rw [nat, e', ← nat]
  refine max_le ?_ (le_max_right ..)
  rw [dist_comm x 0]
  exact IsUltrametricDist.dist_triangle_max _ _ _

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
