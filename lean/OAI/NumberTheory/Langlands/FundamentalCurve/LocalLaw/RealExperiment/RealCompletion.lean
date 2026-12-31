module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.RealPack
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Ultra
import Mathlib.Topology.MetricSpace.Completion

/-!
# Compact state space by metric completion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

namespace RealExperiment

variable (E : RealExperiment D)
variable {I : Type} [Finite I]

/-- Finite configurations exactly. -/
structure ExactKernel {X : Type} (k : X → X → D → ℝ) : Prop where
  to_trial {I : Type} [Finite I] (x : I → X) : ∃ u, ∀ i j, k (x i) (x j) = E.fare u i j
  of_trial {I : Type} [Finite I] (u : (E.trial I).space) :
    ∃ x : I → X, ∀ i j, k (x i) (x j) = E.fare u i j

lemma closed_fares : IsClosed (range (E.fare (I:=I))) :=
  (isCompact_range (continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
    E.fare_at ..)).isClosed

private abbrev Pat := Σ n : ℕ, (E.trial (Fin n)).space

private lemma finite_patterns (s : Finset E.Pat) :
    ∃ (I : Type) (_ : Finite I) (u : (E.trial I).space),
      Nonempty I ∧ ∀ p ∈ s, ∃ x : Fin p.1 → I, ∀ i j, E.fare u (x i) (x j) = E.fare p.2 i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,Classical.ofNonempty,inferInstance,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨I,hI,u,n,h⟩ := ih
    obtain ⟨v,l,r⟩ := E.combine u p.2 .inl .inr (by rintro _ ⟨⟨_,rfl⟩,_,e⟩; cases e)
    refine ⟨_,inferInstance,v,Nonempty.map Sum.inl n,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with e | m
    · subst q; exact ⟨Sum.inr,r⟩
    · obtain ⟨x,a⟩ := h q m
      exact ⟨Sum.inl ∘ x,fun i j => (l ..).trans (a i j)⟩

lemma anchor : ∃ (X : Type) (k : X → X → D → ℝ), E.ExactKernel k := by
  choose J hJ u n h using E.finite_patterns
  let X := ∀ s, J s
  let k' (x y : X) (s) := E.fare (u s) (x s) (y s)
  let U := finUltra E.Pat
  have limit x y t : ∃ z, Tendsto (fun s => k' x y s t) U (𝓝 z) := by
    obtain ⟨z,-,hz⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun s => k' x y s t))
      (le_principal_iff.mpr (show ∀ᶠ s in (U : Filter _), k' x y s t ∈ Icc 0 (1 + radial t)
        from .of_forall (fun s => ⟨E.fare_nonneg ..,E.fare_bound ..⟩)))
    exact ⟨z,hz⟩
  choose k hk using limit
  refine ⟨X,k,⟨?_,?_⟩⟩
  · intro I _ x
    have t : Tendsto (fun s i j => k' (x i) (x j) s) U (𝓝 (fun i j => k (x i) (x j))) :=
      tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr (hk _ _)
    have m s : (fun i j => k' (x i) (x j) s) ∈ range E.fare := by
      obtain ⟨v,b⟩ := E.reindex (u s) (fun i => x i s)
      exact ⟨v,funext fun i => funext (b i)⟩
    obtain ⟨v,e⟩ := E.closed_fares.mem_of_tendsto t (.of_forall m)
    exact ⟨v,fun i j => congrFun (congrFun e.symm i) j⟩
  · intro I _ v
    let := Fintype.ofFinite I
    let g := Fintype.equivFin I
    obtain ⟨w,b⟩ := E.reindex v g.symm
    let p : E.Pat := ⟨_,w⟩
    choose! x hx using fun s => h s p
    let y i : X := fun s => x s (g i)
    refine ⟨y,fun i j => funext fun t =>
      tendsto_nhds_unique_of_eventuallyEq (hk (y i) (y j) t) tendsto_const_nhds ?_⟩
    filter_upwards [mem_finUltra p] with s ps
    exact congrFun ((hx s ps (g i) (g j)).trans (by simpa using b (g i) (g j))) t

namespace ExactKernel

variable {E} {X : Type} {k : X → X → D → ℝ} (h : E.ExactKernel k)

include h

lemma bound (x y : X) (t : D) : k x y t ∈ Icc 0 (1+radial t) := by
  obtain ⟨u,e⟩ := h.to_trial ![x,y]
  rw [show k x y = _ from e 0 1]
  exact ⟨E.fare_nonneg ..,E.fare_bound ..⟩

/-- Metric on anchor vertices (pseudometric). -/
abbrev pseudo (hk : E.ExactKernel k) : PseudoMetricSpace X where
  dist x y := k x y 1
  dist_self x := by
    obtain ⟨u,e⟩ := hk.to_trial (fun _ : Unit => x)
    exact (congrFun (e () ()) _).trans (E.fare_self ..)
  dist_comm x y := by
    obtain ⟨u,e⟩ := hk.to_trial ![x,y]
    rw [show k x y = _ from e 0 1,show k y x = _ from e 1 0]
    exact E.fare_symm ..
  dist_triangle x y z := by
    obtain ⟨u,e⟩ := hk.to_trial ![x,y,z]
    rw [show k x z = _ from e 0 2,show k x y = _ from e 0 1,show k y z = _ from e 1 2]
    exact E.fare_dist_tri ..

variable [PseudoMetricSpace X] (eq : ∀ x y, k x y 1 = dist x y)

include eq

lemma uniform_continuous : UniformContinuous (Function.uncurry k) := by
  refine uniformContinuous_pi.mpr (fun t => ?_)
  have b (x y : X × X) :
      k x.1 x.2 t - k y.1 y.2 t ≤ (1+radial t) * dist x y := by
    obtain ⟨u,e⟩ := h.to_trial ![x.1,x.2,y.1,y.2]
    have a := E.fare_lip u 0 1 2 3 t
    rw [← e,← e,← e,← e, eq, eq] at a
    change k x.1 x.2 t ≤ dist x.1 y.1 + (k y.1 y.2 t + radial t * dist y.2 x.2) at a
    rw [dist_comm y.2] at a
    have l : dist x.1 y.1 ≤ dist x y := le_max_left ..
    have r := mul_le_mul_of_nonneg_left (show dist x.2 y.2 ≤ dist x y from le_max_right ..)
      (radial_pos t).le
    linarith only [a,l,r]
  refine LipschitzWith.uniformContinuous (K := ⟨1+radial t, by linarith [radial_pos t]⟩)
    (LipschitzWith.of_dist_le_mul (fun x y => ?_))
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨b x y,by rw [dist_comm]; exact b y x⟩

lemma compact [CompleteSpace X] : CompactSpace X := by
  refine ⟨isCompact_iff_totallyBounded_isComplete.mpr
    ⟨Metric.totallyBounded_iff.mpr ?_,isClosed_univ.isComplete⟩⟩
  intro b p
  by_contra no
  obtain ⟨a,pa,ab⟩ := exists_between p
  suffices s : ∀ n, ∃ x : Fin n → X, Pairwise (fun i j => a < dist (x i) (x j)) by
    obtain ⟨n,f⟩ := E.no_pack pa
    obtain ⟨x,hx⟩ := s n
    obtain ⟨u,e⟩ := h.to_trial x
    exact f u (fun i j ne => by beta_reduce; rw [← e,eq]; exact hx ne)
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0,fun {i} => i.elim0⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,-,hy⟩ := not_subset.mp (fun s => no ⟨_,finite_range x,s⟩)
    have yx i : a < dist y (x i) :=
      ab.trans_le (le_of_not_gt (fun e => hy (mem_iUnion₂.mpr ⟨_,⟨i,rfl⟩,e⟩)))
    refine ⟨Fin.cons y x,?_⟩
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · contradiction
    · exact yx _
    · rw [dist_comm]; exact yx _
    · exact hx (fun h => ne (congrArg _ h))

end ExactKernel

open UniformSpace

private lemma dense_kernel {E : RealExperiment D} {X Y : Type} [TopologicalSpace Y]
    {k : X → X → D → ℝ} {j : Y → Y → D → ℝ} {g : X → Y}
    (h : E.ExactKernel k) (c : Continuous (Function.uncurry j)) (hd : DenseRange g)
    (ext : ∀ x y, j (g x) (g y) = k x y) : E.ExactKernel j := by
  constructor
  · intro I _ x
    let f (x : I → Y) (i l) := j (x i) (x l)
    have cf : Continuous f := continuous_pi fun i => continuous_pi fun l =>
      c.comp (show Continuous (fun a : I → Y => (a i,a l)) from
        (continuous_apply i).prodMk (continuous_apply l))
    have m : f x ∈ range E.fare := by
      refine (DenseRange.piMap (fun _ : I => hd)).induction_on x
        (E.closed_fares.preimage cf) (fun y => ?_)
      obtain ⟨u,e⟩ := h.to_trial y
      exact ⟨u,funext fun i => funext fun l => ((ext ..).trans (e i l)).symm⟩
    obtain ⟨u,e⟩ := m
    exact ⟨u,fun i l => congrFun (congrFun e.symm i) l⟩
  · intro I _ u
    obtain ⟨x,e⟩ := h.of_trial u
    exact ⟨fun i => g (x i),fun i l => (ext ..).trans (e i l)⟩

lemma compact_kernel :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (k : X → X → D → ℝ),
      E.ExactKernel k ∧ (∀ x y, k x y 1 = dist x y) := by
  obtain ⟨X,k,h⟩ := E.anchor
  let := h.pseudo
  let j := Completion.extension₂ k
  have ext (x y : X) : j x y = k x y :=
    Completion.extension₂_coe_coe (h.uniform_continuous (fun _ _ => rfl)) _ _
  have c : Continuous (Function.uncurry j) :=
    UniformContinuous.continuous (Completion.uniformContinuous_extension₂ k)
  have eq (x y) : j x y 1 = dist x y := by
    refine Completion.induction_on₂ x y
      (isClosed_eq (continuous_pi_iff.mp c _) (continuous_fst.dist continuous_snd)) ?_
    intro a b
    rw [ext,Completion.dist_eq]
    rfl
  suffices hj : E.ExactKernel j from ⟨_,_,hj.compact eq,j,hj,eq⟩
  exact dense_kernel h c Completion.denseRange_coe ext

end RealExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
