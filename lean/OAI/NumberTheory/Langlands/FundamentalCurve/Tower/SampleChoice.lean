module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FullSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HorizonLift
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.MeasureTheory.Langlands.BorelSections
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-!
# Lifting sample displacements to the full group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open MeasureTheory.Langlands

open scoped Ac

open ArithmeticIntersections

open Filter _root_.MeasureTheory Topology

variable {B : Base} (T : Tower B) [T.Valid]

/-- Diagonal choice of a stage at each prime. -/
private lemma diagonal (l : Filter Nat.Primes) (hl : l ≤ cofinite) (P : ℕ → Nat.Primes → Prop)
    (h : ∀ n, ∀ᶠ p in l, P n p) :
    ∃ w : Nat.Primes → ℕ, ∀ n, ∀ᶠ p in l, n ≤ w p ∧ P (w p) p := by
  classical
  refine ⟨fun p => Nat.findGreatest (fun n => P n p) p.val, fun n => ?_⟩
  have hn : ∀ᶠ p in l, n ≤ p.val := by
    apply hl
    change Set.Finite ({p : Nat.Primes | n ≤ p.val}ᶜ)
    exact ((Set.finite_lt_nat n).preimage Subtype.val_injective.injOn).subset
      (fun p hp => not_le.mp (show ¬ n ≤ p.val from hp))
  filter_upwards [hn, h n] with p hnp hp
  exact ⟨Nat.le_findGreatest hnp hp, Nat.findGreatest_spec (P := fun n => P n p) hnp hp⟩

variable [SecondCountableTopology T.K]

lemma exists_motion_lift (l : Filter Nat.Primes) (hl : l ≤ cofinite)
    (tr : ∀ {q r} (hr : q ≤ r), ∀ᶠ p in l, ∀ e,
      LieQuotient.projOfLE hr ((T.motion r).h p e) = (T.motion q).h p e) :
    ∃ m : PrimeMotion B.P T.K, m.retained = Set.univ ∧
      (∀ p, Measurable (m.h p)) ∧
      ∀ q : LieQuotient T.K, ∀ᶠ p in l, ∀ e, q.proj (m.h p e) = (T.motion q).h p e := by
  obtain ⟨q,hm,hc⟩ := LieQuotient.exists_cofinal T.K
  have h (n) : ∀ᶠ p in l, ∀ i : Fin (n+1), ∀ e,
      LieQuotient.projOfLE (hm (Nat.le_of_lt_succ i.isLt)) ((T.motion (q n)).h p e) =
      (T.motion (q i)).h p e :=
    eventually_all.mpr fun i => tr _
  obtain ⟨w,hw⟩ := diagonal l hl _ h
  choose g hg hg' using fun n => measurable_section (map_continuous (q n).proj)
  let m (p) := g (w p) ∘ (T.motion (q (w p))).h p
  have he (p) (e) : (q (w p)).proj (m p e) = (T.motion (q (w p))).h p e := by
    dsimp only [m, Function.comp_apply]
    generalize (T.motion _).h p e = y
    obtain ⟨x,rfl⟩ := (q (w p)).proj_surjective y
    exact hg' _ x
  refine ⟨⟨Set.univ, m⟩, rfl, fun p => (hg _).comp ((Valid.level _).measurable_h p), fun r => ?_⟩
  obtain ⟨n,hn⟩ := hc r
  filter_upwards [hw n, tr hn] with p hp hp' e
  have e' : (q n).proj (m p e) = (T.motion (q n)).h p e := by
    rw [← LieQuotient.projOfLE_proj (hm hp.1), he]
    exact hp.2 ⟨n,Nat.lt_succ_of_le hp.1⟩ e
  change r.proj (m p e) = _
  rw [← LieQuotient.projOfLE_proj hn, e', hp']

private lemma mass_bound {G : Type} [MeasurableSpace G] (m : PrimeMotion B.P G)
    (h : ∀ p, Measurable (m.h p)) (p) : (m.measure p).real Set.univ ≤ 1 := by
  by_cases hp : p ∈ m.retained
  · rw [m.measure_of_mem hp]
    simp only [Measure.real, m.law_eq_map p (h p).aemeasurable, Measure.map_apply (h _) MeasurableSet.univ]
    simp
  · simp [m.measure_of_notMem hp]

theorem horizon_lift (m : PrimeMotion B.P T.K) (hr : m.retained = Set.univ)
    (hm : ∀ p, Measurable (m.h p))
    (h : ∀ q : LieQuotient T.K, ∀ᶠ p in cosparse, ∀ e, q.proj (m.h p e) = (T.motion q).h p e) :
    m.Horizon := by
  obtain ⟨q,hq,hc⟩ := LieQuotient.exists_cofinal T.K
  refine horizonLaw_lift q ?_ (fun n => ?_)
  · intro U hU
    obtain ⟨r,hU⟩ := LieQuotient.exists_kernel_subset hU
    obtain ⟨n,hn⟩ := hc r
    filter_upwards [eventually_ge_atTop n] with i hi
    exact fun _ hg => hU (LieQuotient.le_iff.mp (hn.trans (hq hi)) hg)
  · have hv := Valid.level (T := T) (q n)
    have hmq := (map_continuous (q n).proj).measurable
    refine HorizonLaw.congr_sparse (B' := 1) hv.horizon (mass_bound _ hv.measurable_h) ?_
      (mem_cosparse.mp (inter_mem hv.retained_mem (h (q n)))) ?_
    · intro p
      simpa only [Measure.real, Measure.map_apply hmq MeasurableSet.univ, Set.preimage_univ]
        using mass_bound m hm p
    · intro p hp
      obtain ⟨hp,hp'⟩ := Set.notMem_compl_iff.mp hp
      rw [m.measure_of_mem (by simp [hr]), (T.motion (q n)).measure_of_mem hp,
        m.law_eq_map p (hm p).aemeasurable,
        (T.motion (q n)).law_eq_map p (hv.measurable_h p).aemeasurable, Measure.map_map hmq (hm p)]
      exact congrArg (fun f => Measure.map f _) (funext hp').symm

theorem approximates : T.Approximates T.sample := by
  apply T.approximates_of_exists
  obtain ⟨m,hr,hm,h⟩ := T.exists_motion_lift _ cosparse_le_cofinite
    (fun h => (Valid.transition h).event_map)
  refine ⟨m.sample, ?_, m.selected_of_sparse (mem_cosparse.mp (by simp [hr])),
    fun γ q => γ.theta_map (h q)⟩
  apply PrimeMotion.Horizon.isHorizon _ hm
  exact T.horizon_lift m hr hm h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
