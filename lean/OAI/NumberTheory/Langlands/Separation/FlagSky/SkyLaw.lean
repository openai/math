module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyPass
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.NumberTheory.Langlands.Score.NormalizedLaw

/-!
# Convergence in law consequences
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

variable {I : Type} [Weather I]

private theorem levy_limit {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {f : I → FiniteMeasure X} {m : FiniteMeasure X}
    (h : Tendsto f (skyU I).f (𝓝 m)) (p : ∀ᶠ i in (skyU I).f, IsProbabilityMeasure (f i : Measure X))
    (pm : IsProbabilityMeasure (m : Measure X)) (ν : Measure X) [hν : IsProbabilityMeasure ν] :
    Tendsto (fun i => levyProkhorovDist (f i : Measure X) ν) (skyU I).f
      (𝓝 (levyProkhorovDist (m : Measure X) ν)) := by
  classical
  let a : ProbabilityMeasure X := ⟨_,pm⟩
  let g (i : I) : ProbabilityMeasure X :=
    if e : IsProbabilityMeasure (f i : Measure X) then ⟨_,e⟩ else a
  have hg : Tendsto g (skyU I).f (𝓝 a) := by
    rw [ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds]
    refine h.congr' ?_
    filter_upwards [p] with i hi
    dsimp [g]; erw [dite_eq_left hi]; rfl
  have t := (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto a).comp hg
  let b : ProbabilityMeasure X := ⟨ν,hν⟩
  refine (t.dist (tendsto_const_nhds (x:=LevyProkhorov.ofMeasure b))).congr' ?_
  filter_upwards [p] with i hi
  dsimp [g]; erw [dite_eq_left hi]; rfl

variable {A : I → Stage} {X : Obj A} {f g : SeqScore X} {F G : Score X.Lat}

instance (F : Score X.Lat) : IsProbabilityMeasure F.law :=
  ⟨by rw [← ofReal_measureReal (by finiteness), Score.law_real_univ]; simp⟩

instance (F G : Score X.Lat) : IsProbabilityMeasure (F.pairLaw G) :=
  ⟨by rw [← ofReal_measureReal (by finiteness), Score.pairLaw_real_univ]; simp⟩

theorem Pass.char (h : Pass f F) (t : ℝ) :
    Tendsto (fun i => charFun (f i).nlaw t) (skyU I).f (𝓝 (charFun F.law t)) := by
  simp_rw [charFun_eq_integral_innerProbChar]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    h.has.tendsto_law _


theorem Pass.levy (h : Pass f F) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Tendsto (fun i => levyProkhorovDist (f i).nlaw ν) (skyU I).f (𝓝 (levyProkhorovDist F.law ν)) := by
  refine levy_limit h.has.tendsto_law ?_ (inferInstanceAs (IsProbabilityMeasure F.law)) ν
  filter_upwards [X.rk_pos] with i hi using (f i).isProbabilityMeasure_nlaw hi

theorem Pass.pair_levy (hf : Pass f F) (hg : Pass g G) (ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure ν] :
    Tendsto (fun i => levyProkhorovDist ((f i).npairLaw (g i)) ν) (skyU I).f
      (𝓝 (levyProkhorovDist (F.pairLaw G) ν)) := by
  refine levy_limit (hf.has.tendsto_pairLaw hg.has) ?_
    (inferInstanceAs (IsProbabilityMeasure (F.pairLaw G))) ν
  filter_upwards [X.rk_pos] with i hi using (f i).isProbabilityMeasure_npairLaw (g i) hi

end OAI.NumberTheory.Langlands.Separation.FlagSky
