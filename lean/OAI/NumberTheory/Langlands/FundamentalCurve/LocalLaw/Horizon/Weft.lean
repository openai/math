module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Generator
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Differentiating framed series
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι α : Type} {x : E} {s : Set E} {B : Belt E}

/-- A class of series, uniformly summable on s and
closed under frame differentiation. -/
public structure Weft (B : Belt E) (s : Set E) (f : α → ι → E → ℝ) : Prop where
  silk : ∀ x ∈ s, ∀ a i, Silk (f a i) x
  bound (a) : ∃ M, Summable M ∧ ∀ x ∈ s, ∀ i, ‖f a i x‖ ≤ M i
  turn (a u) : ∃ b, ∀ x ∈ s, ∀ i, crank B (f a i) x u = f b i x

variable {f : α → ι → E → ℝ}

private structure Room (B : Belt E) (s : Set E) : Prop where
  op : IsOpen s
  pre : IsPreconnected s
  silk : ∀ x ∈ s, Silk B x
  unit : ∀ x ∈ s, IsUnit (B x)
  bound : ∃ C, 0 ≤ C ∧ ∀ x ∈ s, ‖Ring.inverse (B x)‖ ≤ C

variable [FiniteDimensional ℝ E]

namespace Weft

variable (w : Weft B s f) (r : Room B s)

omit [FiniteDimensional ℝ E] in
private lemma slope_eq (r : Room B s) (h : x ∈ s) (g : E → ℝ) :
    fderiv ℝ g x = (crank B g x).comp (Ring.inverse (B x)) := by
  refine ContinuousLinearMap.ext (fun u => ?_)
  have e : B x (Ring.inverse (B x) u) = u :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (r.unit x h)) u
  rw [ContinuousLinearMap.comp_apply, crank_apply,e]

include w r

private lemma slope_bound (a) :
    ∃ M, Summable M ∧ ∀ i x, x ∈ s → ‖fderiv ℝ (f a i) x‖ ≤ M i := by
  let b := Module.finBasis ℝ E
  choose v e using fun j => w.turn a (b j)
  choose M p q using fun j => w.bound (v j)
  obtain ⟨C,_,k⟩ := b.exists_opNorm_le (F:=ℝ)
  obtain ⟨D,d,l⟩ := r.bound
  refine ⟨fun i => C * (∑ j, M j i) * D,
    ((summable_sum (fun j _ => p j)).mul_left C).mul_right D,
    fun i x h => ?_⟩
  rw [slope_eq r h]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_mul_of_nonneg_left (l x h) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (k ?_ ?_) d))
  · exact Finset.sum_nonneg (fun j _ => (norm_nonneg _).trans (q j x h i))
  · intro j
    rw [e j x h]
    exact (q j x h i).trans (Finset.single_le_sum
      (fun j _ => (norm_nonneg _).trans (q j x h i)) (Finset.mem_univ j))

private def weave (f : α → ι → E → ℝ) (a) (x) := ∑' i, f a i x

private lemma slope (a) (h : x ∈ s) :
    DifferentiableAt ℝ (weave f a) x ∧
    ∀ u, HasSum (fun i => crank B (f a i) x u) (crank B (weave f a) x u) := by
  obtain ⟨M,p,q⟩ := slope_bound w r a
  obtain ⟨N,n,l⟩ := w.bound a
  have g := hasFDerivAt_tsum_of_isPreconnected p r.op r.pre
    (fun i x h => (w.silk x h a i).has) q h (n.of_norm_bounded (l x h)) h
  refine ⟨g.differentiableAt,fun u => ?_⟩
  unfold weave
  rw [crank_apply _ (fun x => ∑' i, f a i x),g.fderiv]
  exact (ContinuousLinearMap.apply ℝ ℝ (B x u)).hasSum
    (p.of_norm_bounded (fun i => q i x h)).hasSum

private lemma cranked {a b u}
    (e : ∀ x ∈ s, ∀ i, crank B (f a i) x u = f b i x) :
    EqOn (fun x => crank B (weave f a) x u) (weave f b) s :=
  fun x h => ((slope w r a h).2 u).tsum_eq.symm.trans (tsum_congr (e x h))

private lemma silk_sum (a) (h : x ∈ s) : Silk (weave f a) x := by
  have cd (n : ℕ) : ∀ a, ContDiffOn ℝ n (weave f a) s := by
    induction n with
    | zero =>
      intro a
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun y k => (slope w r a k).1.continuousAt.continuousWithinAt
    | succ n ih =>
      intro a
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen r.op]
      refine ⟨fun y k => (slope w r a k).1.differentiableWithinAt, by simp, ?_⟩
      have g : ContDiffOn ℝ n (crank B (weave f a)) s := by
        rw [contDiffOn_clm_apply]
        intro u
        obtain ⟨b,e⟩ := w.turn a u
        exact (ih b).congr (cranked w r e)
      refine (g.clm_comp ?_).congr (fun y k => slope_eq r k _)
      intro y k
      exact ((contDiffAt_ringInverse ℝ (r.unit y k).unit).comp y
        ((r.silk y k).cd.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤)))).contDiffWithinAt
  have g : ContDiffOn ℝ ∞ (weave f a) s :=
    contDiffOn_infty.mpr fun n => cd n a
  filter_upwards [r.op.mem_nhds h] with y k using g.contDiffAt (r.op.mem_nhds k)

private lemma two (a) (h : x ∈ s) (u v) :
    HasSum (fun i => crank B (crank B (f a i)) x u v)
      (crank B (crank B (weave f a)) x u v) := by
  obtain ⟨b,e⟩ := w.turn a v
  have t := r.op.mem_nhds h
  rw [← crank_eval _ ((silk_sum w r a h).crank (r.silk x h)),
    crank_congr B ((cranked w r e).eventuallyEq_of_mem t)]
  refine ((slope w r b h).2 u).congr_fun (fun i => ?_)
  rw [← crank_eval _ ((w.silk x h a i).crank (r.silk x h))]
  exact DFunLike.congr_fun (crank_congr B (by
    filter_upwards [t] with y k using e y k i)) u

omit w r

private lemma room (h : s ∈ 𝓝 x) (b : Silk B x) (u : IsUnit (B x)) :
    ∃ t ⊆ s, x ∈ t ∧ Room B t := by
  have p := b.cont.eventually (Units.isOpen.mem_nhds u)
  let C := ‖Ring.inverse (B x)‖ + 1
  have k : ContinuousAt (fun y => Ring.inverse (B y)) x :=
    ((contDiffAt_ringInverse ℝ u.unit).comp x b.cd).continuousAt
  have l : ∀ᶠ y in 𝓝 x, ‖Ring.inverse (B y)‖ < C :=
    k.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨r,g,m⟩ := Metric.mem_nhds_iff.mp (inter_mem h (b.near.and (p.and l)))
  exact ⟨Metric.ball x r,fun _ e => (m e).1,Metric.mem_ball_self g,Metric.isOpen_ball,
    (convex_ball x r).isPreconnected,fun _ e => (m e).2.1,fun _ e => (m e).2.2.1,
    C,by unfold C; positivity,fun _ e => (m e).2.2.2.le⟩

include w

omit [FiniteDimensional ℝ E] in
private lemma mono {t} (g : t ⊆ s) : Weft B t f where
  silk y e := w.silk y (g e)
  bound a := by
    obtain ⟨M,p,k⟩ := w.bound a
    exact ⟨M,p,fun y e => k y (g e)⟩
  turn a u := by
    obtain ⟨b,k⟩ := w.turn a u
    exact ⟨b,fun y e => k y (g e)⟩

public lemma silk_tsum (h : s ∈ 𝓝 x) (b : Silk B x) (p : IsUnit (B x)) (a) :
    Silk (fun y => ∑' i, f a i y) x := by
  obtain ⟨_,g,k,r⟩ := room h b p
  exact silk_sum (w.mono g) r a k

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {κ : Type} [Fintype κ]

public lemma gen_tsum (h : s ∈ 𝓝 x) (b : Silk B x) (p : IsUnit (B x)) (a)
    (u : κ → E) (z : κ → V) (d : E) :
    gen B x u z d (fun y => ∑' i, f a i y) = ∑' i, gen B x u z d (f a i) := by
  obtain ⟨_,g,k,r⟩ := room h b p
  refine (HasSum.tsum_eq ?_).symm
  unfold gen
  refine ((slope (w.mono g) r a k).2 d).add ?_
  exact hasSum_sum (fun i _ => hasSum_sum (fun j _ => (two (w.mono g) r a k _ _).const_smul _))

end Weft

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
