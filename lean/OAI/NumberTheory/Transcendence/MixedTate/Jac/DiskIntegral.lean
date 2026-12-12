module

public import OAI.NumberTheory.Transcendence.MixedTate.Jac.Moderate
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Integration of logarithmic forms gives moderate path cocycles

Use disk criterion for a form: on all disk germs punctured at zero
(whose composite with the open immersion extends to zero),
the pullback has at worst a simple pole. This is converted to
moderate path evaluation with the following steps:

* Inside a disk, choose a primitive with logarithmic term
  on the universal cover.
* Path increment for all paths via integration along segments
  calculated by fundamental theorem of calculus.
* Match to Betti path evaluator via integration comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jac

open AlgebraicGeometry CategoryTheory Analytic Filter Set Topology Betti

variable {U X D : SchFT qbar} {j : U ⟶ X}

section

variable {M : Type} [TopologicalSpace M] [Plots M]

def derivativeCoeff (α : Form M) (φ : ℂ → M) (z v : ℂ) : ℂ :=
  Ext.eval (fun _ : Fin 1 => v) (α.eval φ z)

def SimplePole (α : Form M) (φ : ℂ → M) : Prop :=
  ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v, z * derivativeCoeff α φ z v = a z * v

variable {α : Form M} {φ : ℂ → M}

lemma SimplePole.template (h : SimplePole α φ) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧ ∃ r : ℂ,
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v, z * derivativeCoeff α φ z v = (z * b z + r) * v := by
  obtain ⟨a,⟨_,ha⟩,he⟩ := h
  refine ⟨dslope a 0, ⟨_,ha.has_fpower_series_dslope_fslope⟩, a 0, ?_⟩
  filter_upwards [he] with z hz v
  have h := sub_smul_dslope a 0 z
  rw [sub_zero, smul_eq_mul] at h
  rw [hz, h, sub_add_cancel]

lemma continuous_fill {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : f =ᶠ[𝓝[≠] (0 : ℂ)] g) : f 0 = g 0 :=
  tendsto_nhds_unique_of_eventuallyEq hf.continuousWithinAt hg.continuousWithinAt h

lemma SimplePole.regular (h : SimplePole α φ) (hφ : SmoothAt φ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∀ v, derivativeCoeff α φ z v = b z * v := by
  obtain ⟨b,hb,r,he⟩ := h.template
  have hc v : ContinuousAt (fun z => derivativeCoeff α φ z v) 0 :=
    (Ext.eval _).continuous_of_finiteDimensional.continuousAt.comp
      (α.contDiffAt_eval (.top hφ)).continuousAt
  have hr : 0 = r := by
    simpa using continuous_fill (continuousAt_id.mul (hc 1))
      (((continuousAt_id.mul hb.continuousAt).add continuousAt_const).mul continuousAt_const)
      (he.mono fun z hz => hz 1)
  subst r
  have he' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ v, derivativeCoeff α φ z v = b z * v := by
    filter_upwards [he,self_mem_nhdsWithin] with z hz hne v
    apply mul_left_cancel₀ hne
    rw [hz, add_zero, mul_assoc]
  refine ⟨b,hb,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp he'] with z hz v
  by_cases hz0 : z = 0
  · rw [hz0]
    exact continuous_fill (hc v) (hb.continuousAt.mul continuousAt_const)
      (he'.mono fun _ h => h v)
  · exact hz hz0 v

lemma primitive {b : ℂ → ℂ} (hb : AnalyticAt ℂ b 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt F (b z) z := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hb.eventually_analyticAt
  have hd : DifferentiableOn ℂ b (Metric.ball 0 r) :=
    fun _ hz => (h hz).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF⟩ := hd.isExactOn_ball
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 r) :=
    fun _ hz => (hF _ hz).differentiableAt.differentiableWithinAt
  exact ⟨F,hFd.analyticAt (Metric.ball_mem_nhds _ hr), (eventually_mem_set.mpr (Metric.ball_mem_nhds _ hr)).mono hF⟩

def cochainCocycle {c : (cochain ℂ M).E 1} (hc : (cochain ℂ M).Cycle c) :
    PathCocycle M ℂ where
  eval p := pathEval p c
  trans p q := pathEval_trans hc p q
  homotopy := pathEval_homotopic hc

variable {c : (cochain ℂ M).E 1} {F : ℂ → ℂ} {S : Set ℂ}

def IsPrimitive (α : Form M) (φ : ℂ → M) (F : ℂ → ℂ) (z : ℂ) : Prop :=
  SmoothAt φ z ∧ ∃ d : ℂ, HasDerivAt F d z ∧ ∀ v, derivativeCoeff α φ z v = d * v

lemma segment_eval
    (hi : (restrictSmooth ℂ M).f 1 c = Form.integralCochain 1 α)
    {x y : M} (p : Path x y) {L : ℝ → ℂ}
    (hL : SmoothOn L (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsPrimitive α φ F (L t))
    (hp : ∀ t : unitInterval, φ (L t) = p t) :
    pathEval p c = F (L 1) - F (L 0) := by
  have hs : SmoothOn (φ ∘ L) (Icc 0 1) :=
    fun _ ht => (h _ ht).1.comp (hL ht)
  rw [pathEval_of_integral hi p hs hp]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F ∘ L)
  · rw [uIcc_of_le zero_le_one]
    intro t ht
    obtain ⟨hφ,d,hF,hd⟩ := h t ht
    rw [α.eval_comp (.top hφ) (hL ht), Ext.eval_pull]
    change HasDerivAt _ (derivativeCoeff α φ _ _) _
    rw [hd, fderiv_apply_one_eq_deriv]
    exact hF.comp t (((smoothAt_iff.mp (hL ht)).self_of_nhds.differentiableAt (by simp)).hasDerivAt)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact ((Ext.eval _).continuous_of_finiteDimensional.continuousAt.comp
      (α.contDiffAt_eval (.top (hs ht))).continuousAt).continuousWithinAt

lemma convex_eval (hc : (cochain ℂ M).Cycle c)
    (hi : (restrictSmooth ℂ M).f 1 c = Form.integralCochain 1 α)
    (hv : Convex ℝ S) (h : ∀ z ∈ S, IsPrimitive α φ F z)
    {x y : S} (p : Path x y) (q : Path (φ x) (φ y))
    (hq : ∀ t, q t = φ (p t)) :
    pathEval q c = F y - F x := by
  let L (t : ℝ) := (1 - t) • x.val + t • y.val
  have hL : ∀ t, SmoothAt L t := fun t => smoothAt_iff.mpr (.of_forall fun u => by
    unfold L; fun_prop)
  have hm (t) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ S :=
    hv x.prop y.prop (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have h0 : L 0 = x := by simp [L]
  have h1 : L 1 = y := by simp [L]
  have ct : Continuous L := continuous_iff_continuousAt.mpr fun t => (hL t).continuousAt
  let l : Path x y :=
    { toFun := fun t => ⟨L t, hm _ t.prop⟩
      continuous_toFun := (ct.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext h0
      target' := Subtype.ext h1 }
  let g : C(S,M) := ⟨S.domRestrict φ, ContinuousOn.domRestrict
    (fun z hz => (h z hz).1.continuousAt.continuousWithinAt)⟩
  have := hv.contractibleSpace ⟨x,x.prop⟩
  have hh := (SimplyConnectedSpace.paths_homotopic p l).map g
  have eq : q = p.map g.continuous := by ext t; exact hq t
  have hseg := segment_eval hi (l.map g.continuous) (L := L) (fun t _ => hL t)
    (fun t ht => h _ (hm t ht)) (fun _ => rfl)
  rw [h0,h1] at hseg
  rw [eq]
  exact (pathEval_homotopic hc hh).trans hseg

lemma IsPrimitive.exp {b : ℂ → ℂ} {r : ℂ} {t : ℂ}
    (hφ : SmoothAt φ (Complex.exp t))
    (he : ∀ v, Complex.exp t * derivativeCoeff α φ (Complex.exp t) v =
      (Complex.exp t * b (Complex.exp t) + r) * v)
    (hF : HasDerivAt F (b (Complex.exp t)) (Complex.exp t)) :
    IsPrimitive α (φ ∘ Complex.exp) (fun t => F (Complex.exp t) + t • r) t := by
  have hs : SmoothAt Complex.exp t := (holAt_iff.mpr analyticAt_cexp).smoothAt
  refine ⟨hφ.comp hs, _, (hF.comp t (Complex.hasDerivAt_exp _)).add
    ((hasDerivAt_id' t).mul_const r), fun v => ?_⟩
  unfold derivativeCoeff
  rw [α.eval_comp (.top hφ) hs, Ext.eval_pull,
    ((Complex.hasDerivAt_exp t).hasFDerivAt.restrictScalars ℝ).fderiv]
  change derivativeCoeff α φ (Complex.exp t) (v * Complex.exp t) = _
  apply mul_left_cancel₀ (Complex.exp_ne_zero t)
  rw [he]
  ring

end

/-- One-form has logarithmic behaviour along all disks. -/
def Logarithmic (j : U ⟶ X) (α : Form (U.pt qfiber)) : Prop :=
  ∀ φ, Disk j φ → SimplePole α φ

lemma moderate_of_integral [IsOpenImmersion j.hom] {α : Form (U.pt qfiber)}
    (h : Logarithmic j α)
    {c : (cochain ℂ (U.pt qfiber)).E 1} (hc : (cochain ℂ (U.pt qfiber)).Cycle c)
    (hi : (restrictSmooth ℂ (U.pt qfiber)).f 1 c = Form.integralCochain 1 α) :
    Moderate j (cochainCocycle hc) where
  regular φ hφ := by
    have hd : Disk j φ := ⟨_, (j.hom.regAt_an j.over _).comp hφ, .rfl⟩
    obtain ⟨b,hb,he⟩ := (h φ hd).regular hφ.smoothAt
    obtain ⟨F,hF,hf⟩ := primitive hb
    have : ∀ᶠ z in 𝓝 0, IsPrimitive α φ F z := by
      filter_upwards [he,hf,hφ.eventually] with z e d hs
      exact ⟨hs.smoothAt, _, d, e⟩
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp this
    exact ⟨F,hF,_,Metric.ball_mem_nhds _ hr,
      fun _ _ p q => convex_eval hc hi (convex_ball ..) (fun _ hz => hb hz) p q⟩
  expansion φ hφ := by
    obtain ⟨b,hb,v,he⟩ := (h φ hφ).template
    obtain ⟨F,hF,hf⟩ := primitive hb
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf.and
      (eventually_nhdsWithin_iff.mp (he.and hφ.eventually_hol)))
    refine ⟨F,hF,v,_,Metric.ball_mem_nhds _ hr, fun x y p q =>
      convex_eval hc hi (F := fun t => F (Complex.exp t) + t • v) (convex_exp_ball _ hr) ?_ p q⟩
    intro t ht
    obtain ⟨d,h⟩ := hb (show Complex.exp t ∈ _ from ht)
    obtain ⟨e,hs⟩ := h (Complex.exp_ne_zero _)
    exact .exp hs.smoothAt e d

variable {d : D ⟶ U}

def RelativeModerate (j : U ⟶ X) (a : relCohom ℂ (d.an qfiber) 1) : Prop :=
  ∃ z : PathCocycle (U.pt qfiber) ℂ, Moderate j z ∧
    ∀ x y, ∀ p : Path (d.an qfiber x) (d.an qfiber y),
      z.eval p = relValue (d.an qfiber) p a

lemma RelativeModerate.of_integral [IsOpenImmersion j.hom] {α : Form (U.pt qfiber)}
    (hl : Logarithmic j α) {hd : ∀ x, SmoothAt (d.an qfiber) x}
    (hc : Form.d α = 0) (hw : Form.pullGlobal _ hd α = 0)
    {a : relCohom ℂ (d.an qfiber) 1}
    (he : (relRestrictSmooth ℂ _ hd).H 1 a = Form.relIntegralClass _ hd 1 α 0) :
    RelativeModerate j a := by
  obtain ⟨c,hc,rfl,hi,hi0⟩ :=
    exists_relIntegral_rep hc (hw.trans (map_zero _).symm) he
  have hc' := (rel_cycle_one_iff.mp hc).1
  refine ⟨_,moderate_of_integral hl hc' hi,fun x y p => ?_⟩
  have e (x) : evalZero (relCorrection (d.an qfiber) c) x = 0 :=
    (evalZero_of_integral hi0 x).trans (Form.value_zero _)
  rw [relValue_cl p hc, e, e, add_zero, sub_zero]
  rfl

def moderateSpace (j : U ⟶ X) (d : D ⟶ U) :
    Submodule ℂ (relCohom ℂ (d.an qfiber) 1) where
  carrier := {a | RelativeModerate j a}
  zero_mem' := ⟨_, .zero, fun _ _ _ => (map_zero _).symm⟩
  add_mem' := by
    rintro a b ⟨z,h,e⟩ ⟨z',h',e'⟩
    refine ⟨_, h.add h', fun x y p => ?_⟩
    rw [map_add, ← e, ← e']; rfl
  smul_mem' := by
    rintro c a ⟨z,h,e⟩
    refine ⟨_, h.linearMap (c • ContinuousLinearMap.id ℂ ℂ), fun x y p => ?_⟩
    rw [relValue_smul, ← e]; rfl

end OAI.NumberTheory.Transcendence.MixedTate.Jac
