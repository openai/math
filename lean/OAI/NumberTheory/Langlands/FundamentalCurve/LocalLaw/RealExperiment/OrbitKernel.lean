module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.RealCompletion
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas.AtlasBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Symmetry
import Mathlib.Algebra.Group.PUnit

/-!
# Transitive group of gauges at infinity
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

structure OrbitKernel (G : Type) [Group G] [TopologicalSpace G] where
  k : G → G → D → ℝ
  exact_kernel : E.ExactKernel k
  continuous : Continuous (Function.uncurry k)
  gauge (a x y) : k (a*x) (a*y) = k x y
  recover {I : Type} (x y : I → G) :
    (∀ z, ∀ s : Finset I, ∃ i ∉ s, x i = z) →
    (∀ i j, i ≠ j → k (y i) (y j) = k (x i) (x j)) →
    ∃ a : G, ∀ i, k (y i) (a*x i) 1 = 0
  faithful (a) : (∀ x, k (a*x) x 1 = 0) → a = 1

end RealExperiment

-- atlas implementation
namespace RealExperiment
variable (E : RealExperiment D)

private def patterns : Arrays Unit (D → ℝ≥0∞) where
  possible {I} _ _ e := ∃ u : (E.trial I).space,
    ∀ i j, i ≠ j → E.fee i j u = e i j

private lemma patterns_good : E.patterns.Good where
  closed {I} _ t := by
    let A : Set ((I → I → D → ℝ≥0∞) × (E.trial I).space) :=
      {p | ∀ i j, i ≠ j → E.fee i j p.2 = p.1 i j}
    have eq : {e | E.patterns.possible t e} = Prod.fst '' A := by
      ext
      constructor
      · rintro ⟨u,h⟩; exact ⟨(_,u),h,rfl⟩
      · rintro ⟨⟨_,u⟩,h,rfl⟩; exact ⟨u,h⟩
    rw [eq]
    refine isClosedMap_fst_of_compactSpace _ ?_
    dsimp [A]
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_pi (E.fee_at i j)).comp continuous_snd) (by fun_prop)
  exists_array {I} _ _ := by
    obtain ⟨u⟩ : Nonempty (E.trial I).space := inferInstance
    exact ⟨fun i j => E.fee i j u,u,fun _ _ _ => rfl⟩
  translate h _ := h
  restrict := by
    rintro I J _ _ _ _ _ _ ⟨u,hu⟩ f _ h
    obtain ⟨v,m⟩ := E.ordinary.restrict (fun _ => zero_lt_one) f (fun _ => rfl) u
    exact ⟨v,fun i j ne => (congrArg costE (m i j)).trans
      ((hu _ _ (f.injective.ne ne)).trans (h i j ne))⟩
  glue := by
    rintro I J K _ _ _ _ _ _ _ ⟨u,hu⟩ ⟨v,hv⟩ f g d _ _ _
    obtain ⟨w,l,r⟩ := E.ordinary.join (fun _ => zero_lt_one) f g (fun _ => rfl)
      (fun _ => rfl) d u v
    exact ⟨fun i j => E.fee i j w,⟨w,fun _ _ _ => rfl⟩,
      fun i j ne => (congrArg costE (l i j)).trans (hu i j ne),
      fun i j ne => (congrArg costE (r i j)).trans (hv i j ne)⟩

private lemma from_state {X : Type} [MetricSpace X] [CompactSpace X]
    {k : X → X → D → ℝ} (h : E.ExactKernel k) (eq : ∀ x y, k x y 1 = dist x y) :
    ∃ C : CG, Nonempty (E.OrbitKernel C.G) := by
  let f x y t := ENNReal.ofReal (k x y t)
  have iff (x y z w) : f x y = f z w ↔ k x y = k z w := by
    simp [funext_iff,f,ENNReal.ofReal_eq_ofReal_iff (h.bound _ _ _).1 (h.bound _ _ _).1]
  have c := (h.uniform_continuous eq).continuous
  let M : Atlas E.patterns := {
    X := X
    s := fun _ => ()
    k := f
    proper := continuous_const.isProperMap
    continuous := continuous_pi fun t => ENNReal.continuous_ofReal.comp (continuous_pi_iff.mp c t)
    sep := by
      intro x y _ l
      have a := congrFun ((iff ..).mp (l y)) 1
      simpa [eq] using a
    possible := by
      intro I _ _ e
      constructor
      · rintro ⟨u,hu⟩
        obtain ⟨x,l⟩ := h.of_trial u
        refine ⟨x,fun _ => rfl,fun i j ne => ?_⟩
        funext t
        rw [← hu i j ne]
        unfold f
        rw [l,E.ofReal_fare]
      · rintro ⟨x,-,p⟩
        obtain ⟨u,l⟩ := h.to_trial x
        refine ⟨u,fun i j ne => ?_⟩
        rw [← p i j ne]
        funext t
        unfold f
        rw [l,E.ofReal_fare] }
  obtain ⟨x₀,-⟩ := M.surj E.patterns_good ()
  obtain ⟨A⟩ := action_result E.patterns_good M
  have : CompactSpace A.G := ⟨A.proper.isCompact_preimage isCompact_univ⟩
  let p (g : A.G) : X := A.act g x₀
  have cp : Continuous p := A.continuous.comp (continuous_id.prodMk continuous_const)
  have pm a b : p (a*b) = A.act a (p b) := A.act_mul ..
  choose q pq using (show ∀ x, ∃ g, p g = x from A.trans x₀)
  refine ⟨⟨A.G⟩,?_⟩
  change Nonempty (E.OrbitKernel A.G)
  refine ⟨⟨fun x y => k (p x) (p y),⟨fun x => h.to_trial (p ∘ x),?_⟩,
    c.comp ((cp.comp continuous_fst).prodMk (cp.comp continuous_snd)),?_,?_,?_⟩⟩
  · intro I _ u
    obtain ⟨x,l⟩ := h.of_trial u
    exact ⟨fun i => q (x i),fun i j => by simpa [pq] using l i j⟩
  · intro a x y
    apply (iff ..).mp
    rw [pm,pm]
    exact A.edge ..
  · intro I x y s e
    obtain ⟨a,-,g⟩ := A.recovery (p ∘ x) (p ∘ y) () (fun z t => by
      obtain ⟨i,hi,hx⟩ := s (q z) t
      exact ⟨i,hi,(congrArg p hx).trans (pq z)⟩) (fun _ => rfl)
        (fun i j ne => (iff ..).mpr (e i j ne))
    refine ⟨a,fun i => ?_⟩
    rw [eq, dist_eq_zero, pm]
    exact g i
  · intro a e
    apply A.faithful
    funext z
    rw [A.act_one]
    have hz := e (q z)
    rwa [eq, dist_eq_zero, pm, pq] at hz

theorem exists_orbit_kernel : ∃ C : CG, Nonempty (E.OrbitKernel C.G) := by
  obtain ⟨_,_,_,_,h,e⟩ := E.compact_kernel
  exact E.from_state h e

end RealExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
