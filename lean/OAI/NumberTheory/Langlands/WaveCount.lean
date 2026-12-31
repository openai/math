module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveConj.WaveConj
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.GramFinite
import OAI.NumberTheory.Langlands.FundamentalCurve.Global
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.UDual.DualDescent
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Counting irreducibles and second countability. -/

public section

namespace OAI.NumberTheory.Langlands

open Function Filter _root_.MeasureTheory ArithmeticIntersections TimeGroup
open scoped Topology

variable {K : Type*} [Group K] [TopologicalSpace K]

lemma secondCountable_of_countable_dual [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [Countable (UDual K)] : SecondCountableTopology K := by
  have (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have hc : Continuous (fun k => fun ρ : UDual K => ρ.ρ k) :=
    continuous_pi fun ρ => ρ.urep.continuous_ρ
  exact (hc.isClosedEmbedding (by
    intro x y e; by_contra hn
    obtain ⟨ρ, h⟩ := exists_udual_separates hn
    exact h (congrFun e ρ))).isEmbedding.secondCountableTopology

namespace FundamentalCurve.Wave

lemma Push.fixedAt [MeasurableSpace K] [BorelSpace K] [Wave K]
    {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [Wave G] {π : K →ₜ* G} (h : Push π)
    (hs : Surjective π) {ρ : UDual G} {p : Nat.Primes}
    (hf : FixedAt ρ p) : FixedAt (ρ.comp π hs) p := by
  intro k
  obtain ⟨c, hc, he⟩ := hf k
  refine ⟨c, by rwa [UDual.dim_comp], ?_⟩
  rw [← h.omega_eq, mapOffOne_eq_restrict_map (map_continuous (TimeGroup.map π)).measurable.aemeasurable,
    ae_restrict_iff' (measurableSet_singleton _).compl] at he
  filter_upwards [ae_of_ae_map (map_continuous _).measurable.aemeasurable he] with z hz ht
  rw [UDual.char_comp]
  refine hz (fun (e : map π z = 1) => (primeTime_pos (p, k)).ne ?_) ht
  exact (congrArg (fun z => z.1.toAdd) e.symm).trans ht

variable [HaveLevelWave] {B : Base} [B.Valid]

lemma fixedAt_level {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G}
    (hm : m.IsLevel) (ρ : UDual G) {p : Nat.Primes}
    (hp : p ∈ m.retained) (hx : ∃ x, ∀ᵐ g ∂m.law p, IsConj g x) :
    @FixedAt G _ _ _ m.toWave ρ p := by
  obtain ⟨x, hx⟩ := hx
  intro k
  refine ⟨ρ.char (x ^ k.val), ρ.urep.norm_char_le _, ?_⟩
  let q := (p,k)
  have hf : Measurable (fun z : TimeGroup G => z.1.toAdd) :=
    Continuous.measurable (by exact continuous_fst)
  refine (ae_restrict_iff' (measurableSet_eq_fun hf (measurable_const (a := primeTime q)))).mp ?_
  change ∀ᵐ z ∂(lieWave m.retainedᶜ m.law).Ω.restrict _, _
  rw [(HaveLevelWave.level hm).prime_of_borel _ (not_not.mpr hp)]
  rw [ae_iff, Measure.smul_apply]
  apply smul_eq_zero_of_right
  rw [← ae_iff, ae_map_iff (Continuous.aemeasurable (by fun_prop))
    (measurableSet_eq_fun
      (show Continuous (fun z : Multiplicative ℝ × G => ρ.char z.2) from
        ρ.urep.continuous_char.comp continuous_snd).measurable measurable_const)]
  change ∀ᵐ g ∂m.law p, ρ.char (g ^ k.val) = _
  filter_upwards [hx] with g hg
  obtain ⟨c, e⟩ := isConj_iff.mp (hg.pow k.val)
  rw [← e]
  exact (ρ.urep.char_conj ..).symm

end FundamentalCurve.Wave

namespace FundamentalCurve

namespace Tower

variable [HaveLevelWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

theorem gramLaws : Wave.GramLaws T.K := T.wave_glues.gramLaws (fun _ => inferInstance)

variable [HaveConj]

theorem eventually_fixedAt (ρ : UDual T.K) : ∀ᶠ p in cofinite, Wave.FixedAt ρ p := by
  obtain ⟨q, σ, rfl⟩ := ρ.eventually_comp_proj.exists
  filter_upwards [Valid.retained_cofinite q, HaveConj.tower q] with p hp he
  exact (T.wave_glues.push q).fixedAt q.proj_surjective
    (Wave.fixedAt_level (Valid.level _) σ hp he)

theorem countable_dual : Countable (UDual T.K) := T.gramLaws.countable T.eventually_fixedAt

end Tower

theorem haveSC_of [HaveLevelWave] [HaveConj] : HaveSC where
  sc T _ := by
    have := T.countable_dual
    exact secondCountable_of_countable_dual

end FundamentalCurve
end OAI.NumberTheory.Langlands
