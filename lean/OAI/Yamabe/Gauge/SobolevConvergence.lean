module
public import OAI.Yamabe.Gauge.SmoothRows

namespace OAI

/-!
# Upgrade convergence to higher Sobolev orders
-/

public noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances
namespace Yamabe.Gauge.Regularity
open Manifolds Sobolev Monopole Filter Topology

sobModels X E
variable [CompactSpace X]
  {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]
  {q : Equation X} {A : Connection X AdjointGaugeGroup}

variable [Boundaryless X]

private abbrev up (n : ℕ) (x : ConfigurationSpace B (m+1)) : ConfigurationSpace B (n+1) :=
  toConfigurationSpace B (n+1) (configuration x)

omit [HighOrder m] [Boundaryless X] in
private theorem up_val (n : ℕ) [HighOrder n] {x : ConfigurationSpace B (m+1)}
    (hs : B.SmoothConfig ⊤ (configuration x)) : (up n x).val = x.val := by
  rw [← configDifference_config (up n x), config_toConfigurationSpace (sobolevConfig_of_xSm hs), configDifference_config]

omit [Boundaryless X] in
private theorem lower_up (n : ℕ) [HighOrder n] {x : ConfigurationSpace B (m+1)}
    (hn : m ≤ n) (hs : B.SmoothConfig ⊤ (configuration x)) :
    B.configDifferences.lower (n+1) (m+1) (up n x) = x := by
  apply config_injective
  rw [cfg_lower (by omega), config_toConfigurationSpace (sobolevConfig_of_xSm hs)]

omit [Boundaryless X] in
private theorem lower_row (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    (n : ℕ) [HighOrder n] {x : ConfigurationSpace B (m+1)}
    (hn : m ≤ n) (hs : B.SmoothConfig ⊤ (configuration x)) :
    B.gaugeAlgebraBundle.lower n m (Row B q.solderForm A n (up n x)) = Row B q.solderForm A m x := by
  have hB : B.Regular ⊤ := Fact.out
  apply HilbertSections.val_injective
  rw [Bundle.lower_val hB.gaugeAlgebraBundle hn]
  funext p
  rw [Row_apply hB (solder hq) hA, Row_apply hB (solder hq) hA, up_val n hs]

omit [Boundaryless X] in
private theorem principal_up (hq : q.RegularBackground B.rotationBundle)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    (n : ℕ) [HighOrder n] {x : ConfigurationSpace B (m+1)}
    (hs : B.SmoothConfig ⊤ (configuration x)) (hz : monopoleMap B q m x = 0) :
    Principal B q.solderForm A (n+1) (up (n+1) x) =
      -sobolevLowerOrder B q A (n+1) (up n x) := by
  have hB : B.Regular ⊤ := Fact.out
  apply HilbertSections.val_injective
  change (Principal B q.solderForm A (n+1) (up (n+1) x)).val =
    -(sobolevLowerOrder B q A (n+1) (up n x)).val
  rw [Rest_val B _ hq hA, lowerOrder, up_val n hs, ← config_eq,
    (Q_eq_zero_iff B m hq x).mp hz, zero_sub, neg_neg]
  funext p
  rw [Principal_apply hB (solder hq) hA, up_val _ hs]

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (B.Regular ⊤)] [Boundaryless X] in
theorem solder_fam
    {P : Type} [TopologicalSpace P] [Space P] {f : P → Equation X}
    (hf : Equation.RegularFamily B.rotationBundle f) :
    B.rotationBundle.SolderFamily ⊤ (fun p => (f p).solderForm) :=
  fun p z => hf.solder p z trivial

/-- Once rows vary in a finite-dimensional smooth direction, convergence upgrades. -/
theorem upgrade
    {P : Type} [TopologicalSpace P] [Space P] {f : P → Equation X}
    (hf : Equation.RegularFamily B.rotationBundle f)
    (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    {ι : Type} {l : Filter ι} {p : ι → P} {p₀ : P} (hp : Tendsto p l (𝓝 p₀))
    {x : ι → ConfigurationSpace B (m+1)} {x₀ : ConfigurationSpace B (m+1)}
    (hs₀ : B.SmoothConfig ⊤ (configuration x₀)) (hz₀ : monopoleMap B (f p₀) m x₀ = 0)
    (hz : ∀ᶠ i in l, monopoleMap B (f (p i)) m (x i) = 0)
    (ht : Tendsto x l (𝓝 x₀))
    {K : Submodule ℝ (B.gaugeAlgebraBundle.SobolevSections m)} (hK : K ≤ smoothRows B m)
    (hfd : FiniteDimensional ℝ K)
    (hmem : ∀ᶠ i in l, Row B (f (p i)).solderForm A m (x i) - Row B (f p₀).solderForm A m x₀ ∈ K) :
    (∀ᶠ i in l, B.SmoothConfig ⊤ (configuration (x i))) ∧
    ∀ n ≥ m, Tendsto (fun i => toConfigurationSpace B (n+1) (configuration (x i))) l (𝓝 (toConfigurationSpace B (n+1) (configuration x₀))) := by
  have hB : B.Regular ⊤ := Fact.out
  have hq (p : P) : (f p).RegularBackground B.rotationBundle := hf.apply p hB.rotationBundle

  -- Smooth rows give smooth configurations by elliptic regularity.
  have hs : ∀ᶠ i in l, B.SmoothConfig ⊤ (configuration (x i)) := by
    filter_upwards [hz, hmem] with i hi hi'
    refine fun z => exact_boot (hq _) hA hi ?_ z (Boundaryless.inside z)
    have h₀ := row_mem (hq p₀) hA hs₀
    exact (smoothRows B m).sub_mem_iff_left h₀ |>.mp (hK hi')

  refine ⟨hs, ?_⟩
  intro n hn
  change Tendsto (fun i => up n (x i)) l (𝓝 (up n x₀))
  induction n, hn using Nat.le_induction with
  | base =>
    simpa only [up, toConfigurationSpace_cfg]
  | succ n hn ih =>
    have : HighOrder n := ⟨(high_order m).trans hn⟩
    have hn' : m ≤ n+1 := by omega

    -- Principal row converges in the next norm, being given on solutions
    -- by a zeroth-order map.
    have hp' : Tendsto (fun i => Principal B (f (p i)).solderForm A (n+1) (up (n+1) (x i))) l
        (𝓝 (Principal B (f p₀).solderForm A (n+1) (up (n+1) x₀))) := by
      rw [principal_up (hq _) hA n hs₀ hz₀]
      have hr := ((smooth_Rest B (n+1) hf (cfam_const hA)).continuous.tendsto _).comp
        (hp.prodMk_nhds ih)
      refine hr.neg.congr' ?_
      filter_upwards [hs, hz] with i hi hi'
      exact (principal_up (hq _) hA n hi hi').symm

    -- Gauge row converges too: it converges in a low norm by continuity, and runs
    -- in a fixed finite-dimensional direction.
    have hr : Tendsto (fun i => Row B (f (p i)).solderForm A (n+1) (up (n+1) (x i))) l
        (𝓝 (Row B (f p₀).solderForm A (n+1) (up (n+1) x₀))) := by
      refine finite_lift (B.gaugeAlgebraBundle.lower (n+1) m) (Bundle.injective_lower hB.gaugeAlgebraBundle hn')
        K hfd ?_ hmem ?_ (lower_row (hq _) hA (n+1) hn' hs₀)
      · have h : Continuous (fun z : P × ConfigurationSpace B (m+1) => Row B (f z.1).solderForm A m z.2) :=
          ((smooth_Row hB (solder_fam hf) (cfam_const hA)).continuous.comp continuous_fst).clm_apply
            continuous_snd
        exact (h.tendsto _).comp (hp.prodMk_nhds ht)
      · filter_upwards [hs] with i hi
        exact lower_row (hq _) hA (n+1) hn' hi

    -- Augmented operator is Fredholm, so we can upgrade convergence.
    have hfred := fredholm_sobolevAugmentedOperator (m := n+1) (solder (hq p₀)) hA
    refine converge_strong _ hfred.isClosed_range hfred.1
      (B.configDifferences.lower (n+1+1) (m+1)) (Bundle.injective_lower hB.configDifferences (by omega))
      (((smooth_sobolevAugmentedOperator hB (solder_fam hf) (cfam_const hA)).continuous.tendsto _).comp hp)
      (hp'.prodMk_nhds hr) ?_
    rw [lower_up (n+1) hn' hs₀]
    exact ht.congr' (hs.mono fun _ hi => (lower_up (n+1) hn' hi).symm)

end Yamabe.Gauge.Regularity

end

end OAI
