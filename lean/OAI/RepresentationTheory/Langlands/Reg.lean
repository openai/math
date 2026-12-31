module

public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Measure.OpenPos
public import OAI.NumberTheory.Langlands.HilbRep.Basic
public import OAI.MeasureTheory.Langlands.L2Integral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regular representation on L²
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MulAction G X] [ContinuousSMul G X]
  (μ : Measure X) [IsFiniteMeasure μ] [SMulInvariantMeasure G X μ]

/-- Regular representation of a group acting on a space of finite measure. -/
def reg : HilbRep G where
  V := Lp ℂ 2 μ
  ρ := {
    toFun g := (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_smul g⁻¹ μ)).toContinuousLinearMap
    map_one' := by
      refine ContinuousLinearMap.ext fun v => Lp.ext ?_
      refine (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul (1 : G)⁻¹ μ)).trans ?_
      exact Eventually.of_forall fun x => by rw [Function.comp_apply, inv_one, one_smul]; rfl
    map_mul' g h := by
      refine ContinuousLinearMap.ext fun v => Lp.ext ?_
      refine (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul (g*h)⁻¹ μ)).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ (measurePreserving_smul g⁻¹ μ)).symm
      filter_upwards [(measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving.ae
        (Lp.coeFn_compMeasurePreserving v (measurePreserving_smul h⁻¹ μ))] with x hx
      rw [Function.comp_apply, mul_inv_rev, mul_smul]
      exact hx.symm
  }
  continuous_ρ v := by
    let b (g : G) : C(X,X) := ⟨_, continuous_const_smul g⁻¹⟩
    have hb : Continuous b :=
      ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.inv.smul continuous_snd)
    exact (continuous_const (y := (v : Lp ℂ 2 μ))).compMeasurePreservingLp hb
      (fun _ => measurePreserving_smul _ _) (by norm_num)

namespace reg

open MeasureTheory.Langlands

variable {G μ}

abbrev lp (v : reg G μ) : Lp ℂ 2 μ := v

lemma coe_ρ (v : reg G μ) (g : G) :
    lp ((reg G μ).ρ g v) =ᵐ[μ] fun x => lp v (g⁻¹ • x) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma unitary : (reg G μ).Unitary :=
  fun _ v => (Lp.compMeasurePreservingₗᵢ ℂ _ _).norm_map (lp v)

/-- Continuous realization on a homogeneous space, recorded as a function on G. -/
def Realizes (p : G → X) (v : reg G μ) (f : G → ℂ) : Prop :=
  ∃ F : X → ℂ, Continuous F ∧ lp v =ᵐ[μ] F ∧ f = F ∘ p

namespace Realizes

variable {p : G → X} {v w : reg G μ} {f g : G → ℂ}

lemma zero : Realizes p (0 : reg G μ) 0 :=
  ⟨0, continuous_const, Lp.coeFn_zero .., rfl⟩

lemma add (hf : Realizes p v f) (hg : Realizes p w g) : Realizes p (v + w) (f + g) := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  obtain ⟨H, hH, he', rfl⟩ := hg
  exact ⟨F + H, hF.add hH, (Lp.coeFn_add _ _).trans (he.add he'), rfl⟩

lemma smul (hf : Realizes p v f) (c : ℂ) : Realizes p (c • v) (c • f) := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  exact ⟨c • F, hF.const_smul c, (Lp.coeFn_smul _ _).trans
    (he.mono fun _ => congrArg (c • ·)), rfl⟩

lemma sum {ι : Type*} (s : Finset ι) {v : ι → reg G μ} {f : ι → G → ℂ}
    (h : ∀ i ∈ s, Realizes p (v i) (f i)) :
    Realizes p (∑ i ∈ s, v i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma right (hf : Realizes p v f) (hp : ∀ g h, p (g*h) = h⁻¹ • p g) (h) :
    Realizes p ((reg G μ).ρ h v) (fun g => f (g*h)) := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  exact ⟨_, hF.comp (continuous_const_smul h⁻¹), (coe_ρ v h).trans
    ((measurePreserving_smul _ _).quasiMeasurePreserving.ae he), funext fun g => by simp [hp]⟩

lemma unique (hf : Realizes p v f) (hg : Realizes p w f) (hp : Function.Surjective p) :
    v = w := by
  obtain ⟨F, -, he, rfl⟩ := hf
  obtain ⟨H, -, he', hf⟩ := hg
  obtain rfl : F = H := hp.injective_comp_right hf
  exact Lp.ext (he.trans he'.symm)

lemma eq [μ.IsOpenPosMeasure] (hf : Realizes p v f) (hg : Realizes p v g) :
    f = g := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  obtain ⟨H, hH, he', rfl⟩ := hg
  rw [(hF.ae_eq_iff_eq μ hH).mp (he.symm.trans he')]

end Realizes

lemma ofFn {p : G → X} (hp : Function.Surjective p) :
    ∃ L : (G → ℂ) →ₗ[ℂ] reg G μ, ∀ v f, Realizes p v f → L f = v := by
  let S : Submodule ℂ (G → ℂ) :=
    { carrier := {f | ∃ v : reg G μ, Realizes p v f}
      zero_mem' := ⟨0, Realizes.zero⟩
      add_mem' := by rintro _ _ ⟨v, hv⟩ ⟨w, hw⟩; exact ⟨_, hv.add hw⟩
      smul_mem' := by rintro c _ ⟨v, hv⟩; exact ⟨_, hv.smul c⟩ }
  choose l hl using (show ∀ f : S, ∃ v : reg G μ, Realizes p v f from fun f => f.property)
  let T : S →ₗ[ℂ] reg G μ :=
    { toFun := l
      map_add' f g := (hl _).unique ((hl f).add (hl g)) hp
      map_smul' c f := (hl _).unique ((hl f).smul c) hp }
  obtain ⟨L, hL⟩ := T.exists_extend
  refine ⟨L, fun v f hv => ?_⟩
  let x : S := ⟨f, v, hv⟩
  exact (LinearMap.congr_fun hL x).trans ((hl x).unique hv hp)

open scoped InnerProductSpace ComplexConjugate

variable [MeasurableSpace G]
  {p : G → X} {v w : reg G μ} {f g : G → ℂ}

lemma realizes_iff (hp : IsQuotientMap p) {ν : Measure G} (hm : MeasurePreserving p ν μ) :
    (∃ v : reg G μ, Realizes p v f) ↔
      Continuous f ∧ Function.FactorsThrough f p ∧ MemLp f 2 ν := by
  constructor
  · rintro ⟨v, F, hF, he, rfl⟩
    exact ⟨hF.comp hp.continuous, fun _ _ => congrArg F,
      ((Lp.memLp _).ae_eq he).comp_measurePreserving hm⟩
  · rintro ⟨hc, hf, hl⟩
    choose s hs using hp.surjective
    let F := f ∘ s
    have he : F ∘ p = f := funext fun g => hf (hs _)
    have hF : Continuous F := hp.continuous_iff.mpr (he.symm ▸ hc)
    have hL : MemLp F 2 μ := by
      rw [← hm.map_eq, memLp_map_measure_iff hF.aestronglyMeasurable hm.measurable.aemeasurable, he]
      exact hl
    exact ⟨hL.toLp F, F, hF, hL.coeFn_toLp, he.symm⟩

lemma Realizes.inner (hf : Realizes p v f) (hg : Realizes p w g) {ν : Measure G}
    (hm : MeasurePreserving p ν μ) :
    ⟪v, w⟫_ℂ = ∫ x, conj (f x) * g x ∂ν := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  obtain ⟨H, hH, he', rfl⟩ := hg
  calc
    _ = ∫ x, conj (F x) * H x ∂μ := by
      refine (L2.inner_def (lp v) (lp w)).trans (integral_congr_ae ?_)
      filter_upwards [he, he'] with x hx hx'
      rw [hx, hx', RCLike.inner_apply']
    _ = _ := by
      rw [← hm.map_eq]
      exact integral_map hm.measurable.aemeasurable (hF.star.mul hH).aestronglyMeasurable

variable [BorelSpace G] [SecondCountableTopology G]
  {α : Type*} [MeasurableSpace α] {ν : Measure α} [SigmaFinite ν] {k : α → ℂ} {b : α → G}

lemma ae_conv (hk : Integrable k ν) (hb : Measurable b)
    {F} (hF : Measurable F) (he : lp v =ᵐ[μ] F) :
    lp (∫ a, k a • (reg G μ).ρ (b a) v ∂ν) =ᵐ[μ] fun x =>
      ∫ a, k a * F ((b a)⁻¹ • x) ∂ν := by
  refine ae_integral_L2 (v := fun a => lp (k a • (reg G μ).ρ (b a) v)) ?_ ?_ ?_
  · change Integrable (fun a => k a • (reg G μ).ρ (b a) v) ν
    refine (hk.norm.mul_const ‖v‖).mono'
      (hk.1.smul (((reg G μ).continuous_ρ v).stronglyMeasurable.comp_measurable hb).aestronglyMeasurable)
      (Eventually.of_forall fun a => ?_)
    rw [norm_smul, unitary]
  · exact hk.1.comp_fst.mul (hF.comp ((hb.comp measurable_fst).inv.smul measurable_snd)).aestronglyMeasurable
  · refine Eventually.of_forall fun a =>
      (Lp.coeFn_smul (k a) (lp ((reg G μ).ρ (b a) v))).trans ?_
    filter_upwards [coe_ρ v (b a), (measurePreserving_smul (b a)⁻¹ μ).quasiMeasurePreserving.ae he]
      with x hx hx'
    rw [Pi.smul_apply, hx, hx']
    rfl

open scoped Pointwise

lemma Realizes.conv (hf : Realizes p v f) (hp : ∀ g h, p (g*h) = h⁻¹ • p g)
    (hk : Integrable k ν) (hb : Measurable b) {s} (hs : IsCompact s)
    (hs' : ∀ᵐ a ∂ν, k a ≠ 0 → b a ∈ s) :
    Realizes p (∫ a, k a • (reg G μ).ρ (b a) v ∂ν)
      (fun g => ∫ a, k a * f (g * b a) ∂ν) := by
  obtain ⟨F, hF, he, rfl⟩ := hf
  refine ⟨_, ?_, ae_conv hk hb hF.measurable he, funext fun _ => by simp [hp]⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨U, hU, hUx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC⟩ := (hs.inv.smul_set hU).exists_bound_of_continuousOn hF.continuousOn
  refine continuousAt_of_dominated (Eventually.of_forall fun _ =>
    hk.1.mul (hF.measurable.comp (hb.inv.smul measurable_const)).aestronglyMeasurable) ?_
    (hk.norm.mul_const C) (Eventually.of_forall fun _ =>
      (continuous_const.mul (hF.comp (continuous_const_smul _))).continuousAt)
  filter_upwards [hUx] with y hy
  filter_upwards [hs'] with a ha
  rw [norm_mul]
  by_cases h : k a = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_left
    (hC _ ⟨_, Set.inv_mem_inv.mpr (ha h), _, hy, rfl⟩) (norm_nonneg _)

end reg

end OAI.RepresentationTheory.Langlands
