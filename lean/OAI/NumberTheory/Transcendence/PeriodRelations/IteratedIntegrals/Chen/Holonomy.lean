module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy
import OAI.NumberTheory.Transcendence.Curves.Integrals.Words
import OAI.NumberTheory.Transcendence.Curves.Punctured
import OAI.NumberTheory.Transcendence.Geo.An.Smooth


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen

open Analytic Curves

/-! ## Reading algebraic forms on test discs

The following fragment through `eval_hol`: adapted (largely verbatim)
from `OAI.NumberTheory.Transcendence/Two/Modular/{Differential,HolOne,RationalForm}.lean`.
-/

def dz : Ext ℂ := Ext.ι (ContinuousLinearMap.id ℝ ℂ)

theorem fderiv_dz {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' z) :
    Ext.ι (fderiv ℝ g z) = g' • dz := by
  rw [dz, ← map_smul, Ext.ι_inj, (h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact DFunLike.ext _ _ fun w => mul_comm w g'

theorem pull_dz {g : ℂ → ℂ} {g' z : ℂ} (h : HasDerivAt g g' z) :
    Ext.pull (fderiv ℝ g z) dz = g' • dz := by
  rw [← fderiv_dz h, dz, Ext.pull_ι]; rfl

section

variable {X : Type} [TopologicalSpace X] [Plots X]

/-- Evaluation property. -/
def HolOne (α : Form X) : Prop :=
  ∀ (p : ℂ → X) z, HolAt p z →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz

namespace HolOne

open Form

section

variable {p : ℂ → X} {z : ℂ} (hp : HolAt p z)

private def Good (p : ℂ → X) (z : ℂ) (a : stalk (p z)) : Prop :=
  ∀ (U : Opens X) (hu : p z ∈ U) (α : Form X U), germ hu α = a →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz

include hp

private theorem good_mk {U : Opens X} (hu : p z ∈ U) {α : Form X U}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f z)
    (e : ∀ᶠ t in 𝓝 z, α.eval p t = f t • dz) :
    Good p z (germ hu α) := by
  intro _ _ _ h
  refine ⟨_, hf, ?_⟩
  filter_upwards [hp.continuousAt.tendsto.eventually ((germ_eq ..).mp h), e]
    with t eq ht using eq.eval.trans ht

private theorem good_add {a b} (ha : Good p z a) (hb : Good p z b) :
    Good p z (a+b) := by
  obtain ⟨U,hu,α,β,rfl,rfl⟩ := germ_surj₂ a b
  obtain ⟨f,hf,e⟩ := ha _ hu α rfl
  obtain ⟨g,hg,e'⟩ := hb _ hu β rfl
  rw [← map_add]
  refine good_mk hp hu _ (hf.fun_add hg) ?_
  filter_upwards [e,e'] with t et et'
  rw [eval_add, et, et', add_smul]

private theorem good_d (c : HolOs (p z)) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).Dx c)) := by
  obtain ⟨U,hu,g,hg,rfl⟩ := exists_holGerm c
  have hf := holAt_iff.mp ((hg hu).comp hp)
  rw [ofHol_Dx_holGerm hu hg]
  refine good_mk hp hu _ hf.deriv ?_
  filter_upwards [hp.eventually, hp.continuousAt.tendsto.eventually
    (U.isOpen.eventually_mem hu), hf.eventually_analyticAt] with t ht hm hd
  rw [eval_d_ofFun ⟨ht.smoothAt, hm⟩]
  exact fderiv_dz hd.differentiableAt.hasDerivAt

private theorem good_smul (c : HolOs (p z)) {a} (ha : Good p z a) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).of c) * a) := by
  obtain ⟨U,hu,α,rfl⟩ := germ_surj a
  obtain ⟨V,hv,g,hg,rfl⟩ := exists_holGerm c
  have hw : p z ∈ U ⊓ V := ⟨hu,hv⟩
  have hg' := hg.mono (show (U ⊓ V : Opens X) ≤ V from inf_le_right)
  obtain ⟨f,hf,e⟩ := ha _ hw _ (germ_restr inf_le_left hw α)
  rw [ofHol_of_holGerm hw hg', ← germ_restr inf_le_left hw α, ← map_mul]
  refine good_mk hp hw _ ((holAt_iff.mp ((hg hv).comp hp)).fun_mul hf) ?_
  filter_upwards [hp.eventually, hp.continuousAt.tendsto.eventually
    ((U ⊓ V : Opens X).isOpen.eventually_mem hw), e] with t ht hm et
  rw [eval_mul, et, eval_ofFun ⟨ht.smoothAt, hm⟩, ← Algebra.smul_def, smul_smul]
  rfl

private theorem good_ι (a : (holDiffStalk (p z)).Omega) :
    Good p z ((ofHol (p z)).f ((holDiffStalk (p z)).ι a)) := by
  induction a using Diff.omega_induction with
  | dx c => exact good_d hp c
  | dlog c =>
    rw [Diff.ι_dlog, Diff.units_Dlog, map_mul]
    exact good_smul hp _ (good_d hp _)
  | add _ _ ha hb =>
    rw [map_add,map_add]
    exact good_add hp ha hb
  | smul _ _ ha =>
    rw [map_smul,Diff.smul_def,map_mul]
    exact good_smul hp _ ha

end

theorem of_raw {α : Form X}
    (h : ∀ x, ∃ a ∈ (holDiffStalk x).cdga.deg 1, (ofHol x).f a = α.raw x) :
    HolOne α := by
  intro p z hp
  obtain ⟨a,ha,e⟩ := h (p z)
  obtain ⟨b,hb⟩ := (holDiffStalk (p z)).gen.surjective ⟨a,ha⟩
  refine good_ι hp b ⊤ trivial α ?_
  have : (holDiffStalk (p z)).ι b = a := congrArg (fun t => t.val) hb
  rw [this, e, raw_of_mem α trivial]

end HolOne
end

open Geo
variable {K : Type} [Field K] (s : K →+* ℂ) {X : SchFT K}

theorem eval_hol (a : ((NΓ K).obj (.op X)).E 1) : HolOne (asForm s a) := by
  refine HolOne.of_raw (fun x => ?_)
  rw [raw_asForm, stalkForm_apply]
  exact ⟨_, (holizeStalk s x).map_mem (a.app _ ()).property, rfl⟩

section
variable {C : Type} [TopologicalSpace C] [Plots C]

def coeff₁ : Ext ℂ →ₗ[ℂ] ℂ := Ext.eval (fun _ : Fin 1 => 1)

@[simp] lemma coeff₁_dz : coeff₁ dz = 1 := by simp [coeff₁, dz]

lemma HolOne.laws {α : Form C} (h : HolOne α) :
    FormLaws (fun p z => coeff₁ (α.eval p z)) where
  analytic {p z} hp := by
    obtain ⟨f,hf,e⟩ := h p z hp
    apply hf.congr
    filter_upwards [e] with t ht
    simp [ht]
  congr _ e := congrArg _ (α.eval_congr e)
  comp {p g z} hp hg := by
    obtain ⟨f,hf,e⟩ := h p (g z) hp
    rw [α.eval_comp ⟨hp.smoothAt,trivial⟩ (holAt_of_analyticAt hg).smoothAt,
      e.self_of_nhds, map_smul, pull_dz hg.differentiableAt.hasDerivAt]
    simp

end

def readForm (a : ((NΓ K).obj (.op X)).E 1) : OneForm (X.pt (Sp.pt s)) :=
  OneForm.ofLaws _ (eval_hol s a).laws

lemma eval_readForm (a : ((NΓ K).obj (.op X)).E 1)
    {p : ℂ → X.pt (Sp.pt s)} {z : ℂ} (hp : HolAt p z) :
    (readForm s a).eval p z = coeff₁ ((asForm s a).eval p z) :=
  OneForm.ofLaws_eval _ _ hp

lemma asForm_eval (a : ((NΓ K).obj (.op X)).E 1)
    {p : ℂ → X.pt (Sp.pt s)} {z : ℂ} (hp : HolAt p z) :
    (asForm s a).eval p z = (readForm s a).eval p z • dz := by
  obtain ⟨f,_,e⟩ := eval_hol s a p z hp
  rw [eval_readForm s a hp,e.self_of_nhds]
  simp

attribute [local irreducible] DiffSpace.sections Geo.toForm

lemma holAtAn {Y : SchFT K} (f : X ⟶ Y) (x) : HolAt (f.an (Sp.pt s)) x :=
  ((SFT.anPlotFunctor (Sp.pt s)).map f).regAt x

lemma pull_readForm {Y : SchFT K} (f : X ⟶ Y) (a : ((NΓ K).obj (.op Y)).E 1) :
    OneForm.pull _ (holAtAn s f) (readForm s a) =
      readForm s (((NΓ K).map f.op).f 1 a) := by
  apply OneForm.ext
  intro p z hp
  rw [OneForm.pull_eval _ _ _ hp, eval_readForm _ _ ((holAtAn s f _).comp hp),
      eval_readForm _ _ hp, ← pull_asForm, Form.eval_pullGlobal hp.smoothAt]

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Chen

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

open Analytic Geo Chen Curves

variable (Y : Curve)

local notation "ι" => algebraMap qbar ℂ

instance instAnalyticCurve : IsAnalyticCurve Y.C := by
  rw [isAnalyticCurve_iff]
  intro x
  have h := Y.X.π.hasDim_an x
  rwa [Y.good.dim] at h

attribute [local irreducible] DiffSpace.sections Geo.toForm

/-- Read an algebraic differential as an analytic one-form. -/
def holForm : Y.Form →ₛₗ[ι] OneForm Y.C where
  toFun a := readForm ι a
  map_add' a b := by
    apply OneForm.ext
    intro p z hp
    erw [OneForm.add_eval, eval_readForm _ _ hp, eval_readForm _ _ hp, eval_readForm _ _ hp]
    erw [map_add (asForm ι), Analytic.Form.eval_add, map_add]
  map_smul' c a := by
    apply OneForm.ext
    intro p z hp
    erw [OneForm.smul_eval, eval_readForm _ _ hp, eval_readForm _ _ hp]
    erw [map_smulₛₗ (asForm ι), Analytic.Form.eval_smul, map_smul]
    rfl

/-- Evaluating the form on a holomorphic plot recovers this coefficient times dz. -/
theorem holForm_spec (a : Y.Form) {p : ℂ → Y.C} {z : ℂ} (hp : HolAt p z) :
    (asForm ι a).eval p z = (Y.holForm a).eval p z • dz :=
  asForm_eval _ _ hp

/-! ## Holonomy -/

variable {a b c : Y.C} {α : Type*}

/-- The iterated integral on any continuous path, as a function of
the path class and a list of algebraic holomorphic differentials.
Chronological (first letter integrated first). -/
def IC (p : πpath a b) (w : List Y.Form) : ℂ :=
  iteratedIntegral p (w.reverse.map Y.holForm)

/-- Same with algebraic endpoints. -/
abbrev I {x y : Y.P} (p : Y.Path x y) (w : List Y.Form) := Y.IC p w

/-- Holonomy series (chronological) in alphabet α. -/
def G (p : πpath a b) (Ω : α → Y.Form) : Series ℂ α .top :=
  .of (fun w => Y.IC p (w.map Ω))

lemma G_apply (p : πpath a b) (Ω : α → Y.Form) (w : List α) :
    Y.G p Ω w = Y.IC p (w.map Ω) :=
  Series.of_apply _ trivial

@[simp] lemma IC_nil (p : πpath a b) : Y.IC p [] = 1 := iteratedIntegral_nil p

lemma IC_add (p : πpath a b) (u : List Y.Form) (r s : Y.Form) (v : List Y.Form) :
    Y.IC p (u ++ (r+s) :: v) = Y.IC p (u ++ r :: v) + Y.IC p (u ++ s :: v) := by
  simp [IC, iteratedIntegral_add]

lemma IC_smul (p : πpath a b) (u : List Y.Form) (c : qbar) (r : Y.Form) (v : List Y.Form) :
    Y.IC p (u ++ (c • r) :: v) = c • Y.IC p (u ++ r :: v) := by
  simp [IC, map_smulₛₗ, iteratedIntegral_smul]
  rfl

private lemma iteratedIntegral_minus (p : πpath a b) (u v : List (OneForm Y.C)) :
    iteratedIntegral p (u ++ v.map (fun f => (-1 : ℂ) • f)) =
      (-1) ^ v.length * iteratedIntegral p (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons r v ih =>
    rw [List.map_cons, iteratedIntegral_smul, ← List.singleton_append,
      ← List.append_assoc, ih, List.length_cons, pow_succ', mul_assoc]
    simp

private lemma G_eq (p : πpath a b) (Ω : α → Y.Form) :
    Y.G p Ω = holonomy .top (fun i => (-1 : ℂ) • Y.holForm (Ω i)) p.symm := by
  let f := fun i => (-1 : ℂ) • Y.holForm (Ω i)
  have e : holonomy .top f p.symm = Series.antipode (holonomy .top f p) := by
    apply (holonomy_isUnit .top f p).mul_left_cancel
    rw [← holonomy_trans, (holonomy_shuffle f p).mul_antipode]
    simp
  ext w hw
  rw [G_apply, e, Series.antipode_apply, holonomy_apply (b := .top) _ _ trivial]
  have d := iteratedIntegral_minus Y p [] (w.reverse.map (fun i => Y.holForm (Ω i)))
  rw [List.nil_append, List.map_map] at d
  change iteratedIntegral p (w.reverse.map f) = _ at d
  rw [d, List.length_map, List.length_reverse, ← mul_assoc, ← mul_pow]
  simp [IC, Function.comp_def]

@[simp] lemma G_refl (a : Y.C) (Ω : α → Y.Form) :
    Y.G (.refl a) Ω = 1 := by
  simp [G_eq]

lemma G_trans (p : πpath a b) (q : πpath b c) (Ω : α → Y.Form) :
    Y.G (p.trans q) Ω = Y.G p Ω * Y.G q Ω := by
  simp [G_eq, holonomy_trans]

lemma G_shuffle (p : πpath a b) (Ω : α → Y.Form) :
    IsShuffle (Y.G p Ω) := by
  rw [G_eq]
  exact holonomy_shuffle ..

lemma IC_shuffle (p : πpath a b) :
    IsShuffle (Y.IC p) := by
  rw [show Y.IC p = Y.G p id by funext w; simp [G_apply]]
  exact G_shuffle ..

lemma IC_trans (p : πpath a b) (q : πpath b c) (w : List Y.Form) :
    Y.IC (p.trans q) w = ∑ z ∈ Series.splits w, Y.IC p z.1 * Y.IC q z.2 := by
  have e := congrArg (fun g : Series ℂ Y.Form .top => g w) (Y.G_trans p q id)
  simpa [Series.mul_apply, G_apply] using e

lemma IC_deriv (p : πpath a b) (u : List Y.Form) (r : Y.Form) :
    HasPathDerivAt (fun _ q => Y.IC q (u ++ [r])) p
      (fun f z => (Y.holForm r).eval f z * Y.IC p u) := by
  simp only [IC, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.map_cons]
  exact iteratedIntegral_deriv_cons ..

@[simp] lemma IC_refl_cons (a : Y.C) (r : Y.Form) (u : List Y.Form) :
    Y.IC (.refl a) (r :: u) = 0 := by
  have e := Y.G_apply (.refl a) id (r :: u)
  simpa using e.symm

variable {Y} {Z : Curve}

lemma pull_holForm (f : Y.X ⟶ Z.X) (a : Z.Form) :
    OneForm.pull _ (holAtAn ι f) (Z.holForm a) = Y.holForm (formPull f a) :=
  pull_readForm _ _ _

lemma IC_map (f : Y.X ⟶ Z.X) (p : πpath a b) (w : List Z.Form) :
    Z.IC (p.map (f.an MixedTate.qfiber)) w = Y.IC p (w.map (formPull f)) := by
  unfold IC
  rw [iteratedIntegral_map p _ (holAtAn ι f)]
  simp [Function.comp_def, pull_holForm]

lemma IC_cast {c d : Y.C} (p : πpath a b) (h : c = a) (k : d = b) (w : List Y.Form) :
    Y.IC (p.cast h k) w = Y.IC p w := by
  subst c d
  simp

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
