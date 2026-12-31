module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Postal
public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon
import OAI.NumberTheory.Langlands.FundamentalCurve.Postal.PostRep

/-! Degree-one vague convergence. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Postal

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory Langlands.TimeGroup _root_.Filter _root_.Topology Set
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    (f : K →ₜ* G)
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open Multiplicative

public theorem horizon [PrimeHorizon K] (hg : ∀ᶠ p in cofinite, Good f p) :
    Horizon f ι where
  finite {w} hc N := by
    obtain ⟨a,ha⟩ := (hc.image continuous_fst).bddAbove
    rw [← compl_compl (Function.support _), ← mem_cofinite]
    have ht : Tendsto (fun v : simple f (F:=F) => Real.log v.1.q - N) cofinite atTop :=
      tendsto_atTop_add_const_right _ (-N) (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp
          (FinPlace.tendsto_q_cofinite.comp Subtype.val_injective.tendsto_cofinite)))
    filter_upwards [ht.eventually (eventually_gt_atTop a)] with v hv
    have e (k) : w (Real.log v.1.q - N,k) = 0 := by
      by_contra! h
      exact hv.not_ge (ha (mem_image_of_mem _ (subset_tsupport _ h)))
    simp [cost,e]
  tendsto {w} hc hw := by
    let H := KF K ι
    let W (z : ZF K ι) := w (z.1.toAdd,f z.2)
    let C (z : ZF K ι) (k : H) := W ((1,k)*z*(1,k)⁻¹)
    let A z := ∫ k, C z k ∂haarProb H
    let J := Prod.fst '' tsupport w
    let S : Set (ZF K ι) := (ofAdd '' J) ×ˢ univ
    have hS : IsCompact S :=
      ((hc.image continuous_fst).image continuous_ofAdd).prod isCompact_univ
    have hC : Continuous (Function.uncurry C) := by
      unfold C W Function.uncurry; fun_prop
    have hC' z k (hz : z ∉ S) : C z k = 0 := by
      by_contra! hn
      exact hz ⟨⟨_, mem_image_of_mem _ (subset_tsupport w hn), by simp⟩, trivial⟩
    have hCi : Integrable (Function.uncurry C) ((kappa H).prod (haarProb H)) := by
      refine hC.integrable_of_hasCompactSupport (.of_support_subset_isCompact
        (hS.prod isCompact_univ) fun p hp => ⟨?_,trivial⟩)
      by_contra! hh
      exact hp (hC' _ _ hh)
    have hA : Continuous A :=
      continuousOn_univ.mp (continuousOn_integral_of_compact_support isCompact_univ
        hC.continuousOn (by simp))
    have hAc : HasCompactSupport A := by
      refine .of_support_subset_isCompact hS (fun z hz => ?_)
      by_contra! h
      exact hz (by simp [A,hC' z _ h])
    have clas (x y : ZF K ι) : A (x*y*x⁻¹) = A y := by
      have cc k : C (x*y*x⁻¹) k = C y (k*x.2) := by
        apply congrArg W
        exact Prod.ext (by simp [mul_comm]) (by simp [mul_assoc])
      unfold A
      simp_rw [cc]
      exact integral_mul_right_eq_self ..
    have avg : (∫ z, A z ∂kappa H) = ∫ z, W z ∂kappa H := by
      unfold A
      rw [integral_integral_swap hCi]
      have cc k : (∫ z, C z k ∂kappa H) = ∫ z, W z ∂kappa H :=
        (integral_mul_left_eq_self (fun z => W (z*(1,k)⁻¹)) (1,k)).trans
          (integral_mul_right_eq_self ..)
      apply (integral_congr_ae (ae_of_all _ cc)).trans
      simp
    have hs : simple f ∈ degreeOne F := by
      have hp : Tendsto (FinPlace.p (K:=F)) cofinite cofinite :=
        le_cofinite_iff_compl_singleton_mem.mpr fun p => (FinPlace.finite_over F p).compl_mem_cofinite
      exact ((hp.eventually hg).degreeOne.and eventually_degreeOne)
    choose z hz using fun v : FinPlace F => nonempty_frobs K ι v
    change Tendsto _ _ (𝓝 (∫ z, W z ∂kappa H))
    rw [← avg]
    refine (PrimeHorizon.tendsto ι hs z (fun v _ => hz v) A hA hAc clas).congr'
      (.of_forall fun N => tsum_congr fun v => ?_)
    rw [cost,representative_one f v.prop (hz v), classLaw,
      mapOrZero_eq_map (by fun_prop), integral_map]
    · unfold A
      have ht := (hz v).1
      simp [H,C,W,ht,add_comm,sub_eq_add_neg]
    · exact (by fun_prop : Continuous _).measurable.aemeasurable
    · exact (by fun_prop : Continuous _).aestronglyMeasurable

end OAI.NumberTheory.Langlands.FundamentalCurve.Postal
