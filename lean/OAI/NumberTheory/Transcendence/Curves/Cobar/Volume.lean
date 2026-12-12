module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Test
import OAI.NumberTheory.Transcendence.Deep.Leading.Wedge
import OAI.NumberTheory.Transcendence.Geo.Log.RawForms

/-!
# The volume form and word integrals

Wedge algebraic representatives of 1-forms. On the swept simplex,
the determinant computing their integral is diagonal and the
integral is ordinary iterated integration.
-/

noncomputable section

open AlgebraicGeometry MeasureTheory KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open Analytic Betti Geo Curve

attribute [local irreducible]
  DiffSpace.sections DiffSpace.into DiffSpace.sectionCup DiffSpace.sectionOne
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  Geo.toForm

variable {n : ℕ}

section
variable {α : Type} {w : α → ℝ → ℂ}

lemma continuous_wordIntegral (hw : ∀ i, Continuous (w i)) (m : List α) :
    Continuous (wordIntegral w m) := by
  induction m with
  | nil => simp [wordIntegral, continuous_const]
  | cons a m ih =>
    change Continuous (fun t => wordIntegral w (a::m) t)
    simp only [wordIntegral]
    exact intervalIntegral.continuous_primitive (fun _ _ => ((hw a).mul ih).intervalIntegrable _ _) 0

lemma integral_tail (hw : ∀ i, Continuous (w i)) (m : List α) (l : Fin n → α) :
    (∫ t in ordered n,
      (∏ i, w (l i) (t i)) * wordIntegral w m (hi t (Fin.last n))) =
      wordIntegral w (List.ofFn l ++ m) 1 := by
  induction n generalizing m with
  | zero =>
    rw [integral_ordered_zero]
    simp
  | succ n ih =>
    have hc : Continuous (fun t : Fin (n+1) → ℝ =>
        (∏ i, w (l i) (t i)) * wordIntegral w m (hi t (Fin.last _))) :=
      (continuous_finsetProd _ (fun _ _ => (hw _).comp (continuous_apply _))).mul
        ((continuous_wordIntegral hw m).comp
          ((continuous_apply _).comp (contDiff_hi (d := 0)).continuous))
    rw [integral_ordered_eq (hc.continuousOn.integrableOn_compact (isCompact_ordered _)) (Fin.last n)]
    rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc, ← ih]
    refine setIntegral_congr_fun (measurableSet_ordered n) fun t ht => ?_
    rw [lo_last, integral_Icc_eq_integral_Ioc, List.singleton_append, wordIntegral,
      intervalIntegral.integral_of_le (by simpa using lo_le_hi ht (Fin.last n)),
      ← integral_const_mul]
    congr 1
    ext y
    rw [Fin.prod_univ_castSucc, Fin.insertNth_last,
      show Fin.last (n+1) = (Fin.last n).succ from rfl, hi_succ]
    simp [mul_assoc]

lemma integral_word (hw : ∀ i, Continuous (w i)) (l : Fin n → α) :
    (∫ t in ordered n, ∏ i, w (l i) (t i)) =
      wordIntegral w (List.ofFn l) 1 := by
  simpa only [wordIntegral, mul_one, List.append_nil] using integral_tail hw [] l
end

open SFT
open scoped ContDiff

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {s : k →+* ℂ} {c : ℝ → Sol s A}

lemma contDiff_sol (hc : ∀ t, SmoothAt c t) (a : A) :
    ContDiff ℝ ∞ (fun t => c t a) :=
  contDiff_iff_contDiffAt.mpr fun t => ((Sol.regAt_apply _ _).comp (hc t)).contDiffAt

lemma continuous_pullCoeff (hc : ∀ t, SmoothAt c t) (l : List (A × A)) :
    Continuous (pullCoeff c l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    exact ((contDiff_sol hc p.1).continuous.mul
      ((contDiff_sol hc p.2).continuous_deriv (by simp))).add ih

variable {X : SchFT k}

lemma exists_function (f : Γ(X.X, ⊤)) :
    ∃ a : X.AlgForms.E 0, ∀ s,
      asForm s a = Form.ofFun _ (holOn_evalΓ s f).smoothOn := by
  let Z := (LogFam.ofSFT _).obj X
  obtain ⟨a, ha⟩ := Z.exists_rawVal _ (Z.rawOf_mem (X.X.rawOf _ f))
    (fun p _ => Z.regAt_rawOf (X.X.regOn_rawOf _ f p trivial))
  refine ⟨a, fun s => asForm_of s fun p => ?_⟩
  erw [← Scheme.rawOf_apply]
  with_unfolding_all exact congrFun ha p

variable [SmoothCurve k A]

lemma eval_global (t : Sol s A) (a : A) :
    t.affPt.val.evalΓ (Sp.global a) = t a := by
  erw [Scheme.pt.evalΓ_global, Sp.toRingHom_pt]
  rfl

def Reads (a : (aff k A).AlgForms.E 1) (l : List (A × A)) : Prop :=
  ∀ (s : k →+* ℂ) (c : ℝ → Sol s A) (t), SmoothAt c t →
    ∃ v : Cov ℝ, (asForm s a).eval (Sol.affPt ∘ c) t = Ext.ι v ∧ v 1 = pullCoeff c l t

variable (k) in
lemma exists_reads (l : List (A × A)) :
    ∃ a : (aff k A).AlgForms.E 1, Reads a l := by
  induction l with
  | nil => exact ⟨0, fun _ _ _ _ => ⟨0, by simp, rfl⟩⟩
  | cons p l ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨x, hx⟩ := exists_function (X := aff k A) (Sp.global p.1)
    obtain ⟨y, hy⟩ := exists_function (X := aff k A) (Sp.global p.2)
    refine ⟨algWedge (k := 1) rfl x ((aff k A).AlgForms.d rfl y) + a, fun s c t hc => ?_⟩
    obtain ⟨v, he, hv⟩ := ha s c t hc
    have ht := Tests.top ((Sol.regAt_affPt _).comp hc)
    rw [map_add, Form.eval_add, he, asForm_wedge, hx, asForm_d, hy, Form.eval_mul,
      Form.eval_ofFun ht, Form.eval_d_ofFun ht]
    dsimp only [Function.comp_def]
    erw [eval_global, funext (fun z => eval_global (c z) p.2)]
    exact ⟨c t p.1 • fderiv ℝ (fun z => c z p.2) t + v,
      by rw [map_add, map_smul, Algebra.smul_def], by simp [hv, pullCoeff]⟩

variable (k) in
lemma exists_log_reads (u : Aˣ) :
    ∃ a : (aff k A).AlgForms.E 1, (aff k A).ExtendsLog a ∧ Reads a [((u⁻¹).val, u.val)] := by
  let f : Γ((aff k A).X, ⊤)ˣ := Units.map Sp.global.toMulEquiv.toMonoidHom u
  refine ⟨_, extendsLog_dlog _ f, fun s c t hc => ?_⟩
  erw [asForm_dlog, Form.eval_dlog _ _ (Tests.top ((Sol.regAt_affPt _).comp hc)),
    show f.val = Sp.global u.val from rfl]
  dsimp only [Function.comp_def]
  erw [eval_global, funext (fun z => eval_global (c z) u.val)]
  have hm : (c t u.val)⁻¹ = c t (u⁻¹).val := by
    symm
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [hm, ← map_smul]
  exact ⟨_, rfl, by simp [pullCoeff]⟩

/-- Wedge all the forms. -/
def wedgeAll : ∀ {m : ℕ}, (Fin m → X.AlgForms.E 1) → X.AlgForms.E m
  | 0, _ => algOne X
  | _+1, f => algWedge (by omega) (f 0) (wedgeAll (f ∘ Fin.succ))

lemma log_wedgeAll (f : Fin n → X.AlgForms.E 1) (h : ∀ i, X.ExtendsLog (f i)) :
    X.ExtendsLog (wedgeAll f) := by
  induction n with
  | zero => exact extendsLog_one _
  | succ n ih => exact (h _).wedge (by omega) (ih _ (fun _ => h _))

lemma eval_wedgeAll {m : ℕ} (f : Fin m → X.AlgForms.E 1)
    {p : (Fin n → ℝ) → X.pt (Sp.pt s)} {t} (h : SmoothAt p t) :
    (asForm s (wedgeAll f)).eval p t =
      (List.ofFn fun i => (asForm s (f i)).eval p t).prod := by
  induction m with
  | zero =>
    rw [wedgeAll, asForm_one, Form.eval_one (Tests.top h)]
    simp
  | succ m ih => rw [wedgeAll, asForm_wedge, Form.eval_mul, ih, List.ofFn_succ, List.prod_cons]; rfl

variable {x y : Sol (.id k) A}

def transport (i : Fin n) (a : (aff k A).AlgForms.E 1) : (power k A n).AlgForms.E 1 :=
  ((NΓ k).map (get _ i).op).f _ a

lemma Reads.sweep_eval {a : (aff k A).AlgForms.E 1} {l} (h : Reads a l) (i : Fin n)
    {p : Path (x.extend s) (y.extend s)} (hp : ∀ t, SmoothAt p.extend t) (t : Fin n → ℝ) :
    ∃ v : Cov (Fin n → ℝ), (asForm s (transport i a)).eval (sweep p) t = Ext.ι v ∧
      ∀ j, v (timeVector j) = if i = j then pullCoeff p.extend l (t i) else 0 := by
  let r : (Fin n → ℝ) →L[ℝ] ℝ := .proj i
  obtain ⟨u, he, hu⟩ := h s _ (r t) (hp _)
  rw [transport, ← pull_asForm, Form.eval_pullGlobal (sweep_smooth hp _),
    show (get (aff k A) i).an (Sp.pt s) ∘ sweep p = (Sol.affPt ∘ p.extend) ∘ r
      from funext fun _ => get_sweep p _ i,
    Form.eval_comp _ (f := r) (Tests.top ((Sol.regAt_affPt _).comp (hp _))) (regAt_apply i)]
  rw [r.fderiv, he, Ext.pull_ι]
  refine ⟨_, rfl, fun j => ?_⟩
  change u (timeVector j i) = _
  rw [timeVector_apply]
  split
  · exact hu
  · exact map_zero _

variable [Geo.Comparison] [IteratedComparison]

lemma tested_volume {w : Fin n → Ω[A⁄k]} (l : Fin n → List (A × A))
    (he : ∀ i, w i = omegaExpr k (l i))
    (a : Fin n → (aff k A).AlgForms.E 1) (ha : ∀ i, Reads (a i) (l i)) :
    Tested w (topClass x y (wedgeAll (fun i => transport i (a i)))) := by
  intro s p hp hc
  have e : List.ofFn w = (List.ofFn l).map (omegaExpr k) := by simp [funext he, Function.comp_def]
  rw [eval_topClass _ hp, e, IteratedComparison.word p hc (by simp),
    ← integral_word (continuous_pullCoeff hp)]
  congr 1
  ext t
  choose v hv heval using fun i => (ha i).sweep_eval i hp t
  rw [eval_wedgeAll _ (sweep_smooth hp _)]
  simp_rw [hv]
  rw [← Ext.wedge_def, Ext.eval_wedge, ← Matrix.det_diagonal]
  exact congrArg Matrix.det (Matrix.ext fun i j => by rw [Matrix.of_apply, heval, Matrix.diagonal_apply])

public theorem assemblyStepSimplexClasses : SimplexClasses := by
  intro k A _ _ _ _ x y n w
  choose l hl using fun i => exists_omegaExpr (w i)
  choose a ha using fun i => exists_reads k (l i)
  exact ⟨_, tested_volume l (fun i => (hl i).symm) a ha⟩

public theorem assemblyStepLogSimplexClasses [LogGammaInj] : LogSimplexClasses := by
  intro k A _ _ _ _ x y n w h
  choose u hu using h
  choose a ha hr using fun i => exists_log_reads k (u i)
  have he (i) : w i = omegaExpr k [(((u i)⁻¹).val, (u i).val)] := by simp [hu, omegaExpr]
  refine ⟨_, topClass_mem_FD x y _ ?_, tested_volume _ he a hr⟩
  exact log_wedgeAll _ (fun i => (ha i).map _)

end OAI.NumberTheory.Transcendence.Curves.Cobar
