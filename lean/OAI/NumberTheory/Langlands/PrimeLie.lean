module

public import OAI.NumberTheory.Langlands.Slice
public import OAI.NumberTheory.Langlands.MotionRational
public import OAI.NumberTheory.Langlands.CompactBasic

/-! Good primes at Lie levels. -/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma goodPrime_iff (p : FinPlace ℚ) (S : Set K) :
    goodPrime K p S ↔ goodAt K (.id ℚ) p (Subtype.val ⁻¹' S) :=
  ⟨fun h x hx k hk => h x hx k hk, fun h x hx k hk =>
    h x hx ((KF.rational K _).symm k) hk⟩

variable [PrimeDistribution K]

lemma eventually_goodPrime {S : Set K} (hS : S ∈ 𝓝 1) :
    ∀ᶠ p in cofinite, goodPrime K p S := by
  simp only [goodPrime_iff]
  exact PrimeDistribution.small _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hS)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsLie G]

theorem eventually_goodAt (f : KF K ι →ₜ* G) :
    ∀ᶠ v in cofinite, goodAt K ι v {k | f k = 1} := by
  obtain ⟨U, hU, hm⟩ := IsLie.nss_zpow G
  rw [← map_one f] at hU
  filter_upwards [PrimeDistribution.small ι
    (f.continuous.continuousAt.preimage_mem_nhds hU)] with v hv
  intro x hx k hk
  refine hm _ (fun n => ?_)
  rw [← map_zpow]
  have : (1, k) ^ n ∈ x.DF ι := (x.DF ι).zpow_mem hk n
  exact hv x hx _ (by simpa using this)

theorem eventually_goodAt_ZF (f : ZF K ι →ₜ* G) :
    ∀ᶠ v in cofinite, goodAt K ι v {k | f (1, k) = 1} :=
  eventually_goodAt (f.comp (.inr _ _))

theorem eventually_goodPrime_ker (f : K →ₜ* G) :
    ∀ᶠ p in cofinite, goodPrime K p {k | f k = 1} := by
  simp only [goodPrime_iff]
  exact eventually_goodAt (f.comp (KF.subtype K (.id ℚ)))

end OAI.NumberTheory.Langlands
