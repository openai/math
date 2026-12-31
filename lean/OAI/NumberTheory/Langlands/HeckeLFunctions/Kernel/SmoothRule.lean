module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.RuleLift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regularized substitutions on smooth graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

omit [HasContact K] in
lemma turn_degree (u : C_c(PlacePt K, ℂ)) (r) :
    deg K (turnC r u) = scale r * deg K u := by
  have e := (measurePreserving_smul r (placeMeasure K)).integral_comp
    (Homeomorph.smul r).measurableEmbedding u
  rw [deg_eq, deg_eq]
  simp_rw [turnC_apply]
  rw [integral_smul, e, Complex.real_smul]

section
omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (K) in
def smoothGraphs : Submodule ℂ C_c(TimeGroup K, ℂ) where
  carrier := {b | CylTest b}
  zero_mem' := cylTest_zero
  add_mem' h k := CylTest.add h k
  smul_mem' c _ h := CylTest.const_smul c h

lemma mem_smoothGraphs (b) : b ∈ smoothGraphs K ↔ CylTest b := Iff.rfl

lemma swing_smooth (r s) {b} (h : b ∈ smoothGraphs K) :
    swing r s b ∈ smoothGraphs K := by
  rw [mem_smoothGraphs] at *
  exact ((h.comp_mul_right s⁻¹).comp_mul_left r).const_smul (scale r)

lemma checkGraph_smooth {b} (h : b ∈ smoothGraphs K) :
    checkGraph b ∈ smoothGraphs K := by
  rw [mem_smoothGraphs] at *
  exact h.comp_inv.smul_left (cylSmooth_of_time (f := fun t => Real.exp (-t)) (by fun_prop))

end

lemma Regular.bar_csmul {x : PlacePt K} {b : TimeGroup K → ℂ}
    (h : Regular x b) (c : ℂ) :
    bar x (c • b) = c • bar x b :=
  h.bar_clm (c • ContinuousLinearMap.id ℝ ℂ)

lemma Regular.bar_real {x : PlacePt K} {b : TimeGroup K → ℂ}
    (h : Regular x b) (hb : ∀ z, (b z).im = 0) :
    (bar x b).im = 0 := by
  have e : Complex.imCLM ∘ b = (0 : ℂ →L[ℝ] ℝ) ∘ b :=
    funext fun z => hb z
  exact (h.bar_clm Complex.imCLM).symm.trans ((congrArg (bar x) e).trans (h.bar_clm _))

variable [LocalReg K]

variable (K) in
def smoothRule : SubRule (TimeGroup K) C_c(PlacePt K, ℂ) (smoothGraphs K) where
  unary := turnC
  both r s := (swing r s).restrict (fun _ => swing_smooth r s)
  swap := checkGraph.restrict (fun _ => checkGraph_smooth)
  collapse := {
    toFun b := localDiag b.val b.prop
    map_add' b c := by
      ext1 x
      exact (ok b.prop x).regular.bar_add (ok c.prop x).regular
    map_smul' c b := by
      ext1 x
      exact (ok b.prop x).regular.bar_csmul c
  }

lemma smooth_collapse (b) :
    (smoothRule K).collapse b = localDiag b.val b.prop := rfl

lemma smooth_fits : FitsProfiles LinearMap.id (deg K) (smoothRule K) where
  injective := Function.injective_id
  degree _ := rfl
  turn _ _ := rfl
  both _ _ _ := rfl
  swap _ := rfl
  transverse b hb u hu := by
    have he : b.val 1 = 0 := by
      by_contra h; exact hb (subset_tsupport _ h)
    ext1 x
    exact (bar_vanish x he).trans (hu x).symm

lemma smooth_laws : (smoothRule K).Laws := by
  apply smooth_fits.laws turnC_one (fun r s u => turnC_mul u r s)
  · intro b; ext1 x
    exact bar_reverse x b.val
  · intro r b; ext1 x
    exact bar_both x r b.val

/-- Regularized substitutions (kern:substitutions):
extended pull, functoriality, class compatibility. -/
theorem smooth_works {H : Harmonic K} [Nontrivial H] [(land K).DivPull]
    (g : Geometry H) (c : Calibration H) :
    Works LinearMap.id (deg K) (smoothRule K) H :=
  smooth_fits.works g smooth_laws {
    degree := fun r u => turn_degree u r
    nuclear := fun b => c.smooth b.prop
    diagonal := fun b => c.trace b.val b.prop
  }

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [LocalReg K] in
/-- Every smooth-graph profile also occurs as a permitted complex
profile on the power with unrestricted permissions, so the cycle in
`Works` applies coherently to every substitution output. -/
lemma smooth_all_lift (P : Permission (TimeGroup K)) (hp : ∀ p, P.perm p = Set.univ)
    (f : Profiles C_c(PlacePt K, ℂ) (smoothGraphs K) P.n) :
    ∃ v : P.DvsC (PlacePt K), Lift LinearMap.id v f :=
  lift_exists_iff.mpr
    ⟨fun _ => ⟨_,rfl⟩, fun p => by rw [hp p]; exact Set.subset_univ _⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
