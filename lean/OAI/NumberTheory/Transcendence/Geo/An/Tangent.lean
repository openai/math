module

public import OAI.NumberTheory.Transcendence.Geo.An.HolOs
public import OAI.NumberTheory.Transcendence.Geo.An.HolDiff
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Tangent space of a plot space

Tangent vectors, defined via scalar-valued holomorphic germs, are functorial
with respect to holomorphic maps. On a finite-dimensional complex vector
space this recovers the usual tangent space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology Function

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
  {x : X} {y : Y} {z : Z}

abbrev Tg (x : X) := HolRing.Tangent (HolOs x)

namespace Tg

/-- Evaluate on a scalar function. Zero if not holomorphic there. -/
def eval (v : Tg x) (f : X → ℂ) : ℂ := v (holGerm x f)

lemma ext {v w : Tg x} (h : ∀ f, HolAt f x → v.eval f = w.eval f) : v = w := by
  refine RingHom.Tangent.ext fun a => ?_
  rw [← a.holGerm_rep]
  exact h a.rep a.holAt_rep

@[simp] lemma zero_eval (f : X → ℂ) : (0 : Tg x).eval f = 0 := rfl

variable (v w : Tg x)

@[simp] lemma add_eval (f : X → ℂ) : (v + w).eval f = v.eval f + w.eval f := rfl

@[simp] lemma smul_eval (c : ℂ) (f : X → ℂ) : (c • v).eval f = c * v.eval f := rfl

variable {f g : X → ℂ}

lemma eval_congr (h : f =ᶠ[𝓝 x] g) : v.eval f = v.eval g :=
  congrArg v (holGerm_congr h)

lemma eval_of_not (h : ¬ HolAt f x) : v.eval f = 0 := by
  erw [eval, holGerm, dite_eq_right h, map_zero]

@[simp] lemma eval_const (c : ℂ) : v.eval (fun _ => c) = 0 := by
  rw [eval, holGerm_const, v.base]

lemma eval_add (hf : HolAt f x) (hg : HolAt g x) :
    v.eval (fun y => f y + g y) = v.eval f + v.eval g := by
  simp only [eval, holGerm_add hf hg, map_add]

lemma eval_sub (hf : HolAt f x) (hg : HolAt g x) :
    v.eval (fun y => f y - g y) = v.eval f - v.eval g := by
  simp only [eval, holGerm_sub hf hg, map_sub]

lemma eval_neg (hf : HolAt f x) :
    v.eval (fun y => -f y) = -v.eval f := by
  simp only [eval, holGerm_neg hf, map_neg]

lemma eval_mul (hf : HolAt f x) (hg : HolAt g x) :
    v.eval (fun y => f y * g y) = f x * v.eval g + g x * v.eval f := by
  rw [eval, holGerm_mul hf hg, v.leibniz]
  simp [value_holGerm hf, value_holGerm hg, eval]
  rfl

end Tg

section dHol

open scoped Classical in
/-- Derivative of a holomorphic function, allowing an equality on points.
Zero replacing the derivative where not holomorphic. -/
def dHol' (f : X → Y) (e : f x = y) : Tg x →ₗ[ℂ] Tg y :=
  if h : HolAt f x then (HolOs.pull' f h e).tangent else 0

def dHol (f : X → Y) (x : X) : Tg x →ₗ[ℂ] Tg (f x) := dHol' f rfl

@[simp] lemma dHol'_rfl (f : X → Y) (x : X) :
    dHol' f (x := x) rfl = dHol f x := rfl

variable {f f' : X → Y} {g : Y → Z}

lemma dHol'_of_not (h : ¬ HolAt f x) (e : f x = y) : dHol' f e = 0 := dite_eq_right h

lemma dHol_of_not (h : ¬ HolAt f x) : dHol f x = 0 := dHol'_of_not h rfl

lemma dHol'_apply (hf : HolAt f x) (e : f x = y) (v : Tg x) (a : HolOs y) :
    dHol' f e v a = v (HolOs.pull' f hf e a) := by
  rw [dHol', dite_eq_left hf]
  rfl

lemma dHol_apply (hf : HolAt f x) (v : Tg x) (a : HolOs (f x)) :
    dHol f x v a = v (HolOs.pull f hf a) := dHol'_apply hf rfl v a

lemma dHol'_eval (hf : HolAt f x) (e : f x = y) (v : Tg x)
    {u : Y → ℂ} (hu : HolAt u y) :
    (dHol' f e v).eval u = v.eval (u ∘ f) := by
  rw [Tg.eval, dHol'_apply hf, HolOs.pull'_holGerm _ _ _ hu]
  rfl

lemma dHol_eval (hf : HolAt f x) (v : Tg x)
    {u : Y → ℂ} (hu : HolAt u (f x)) :
    (dHol f x v).eval u = v.eval (u ∘ f) :=
  dHol'_eval hf rfl v hu

@[simp]
lemma dHol_id (x : X) : dHol id x = LinearMap.id := by
  exact LinearMap.ext fun v => Tg.ext fun _ hu => dHol_eval regAt_id v hu

@[simp]
lemma dHol_id' (x : X) : dHol (fun t => t) x = LinearMap.id := dHol_id x

@[simp]
lemma dHol_const (x : X) (y : Y) : dHol (fun _ => y) x = 0 :=
  LinearMap.ext fun v => Tg.ext fun u hu =>
    (dHol_eval regAt_const v hu).trans (v.eval_const (u y))

lemma dHol'_congr (h : f =ᶠ[𝓝 x] f') {e : f x = y} {e' : f' x = y} :
    dHol' f e = dHol' f' e' := by
  by_cases hf : HolAt f x
  · rw [dHol', dHol', dite_eq_left hf, dite_eq_left (hf.congr h), HolOs.pull'_congr h hf (hf.congr h) e e']
  · rw [dHol'_of_not hf, dHol'_of_not (fun hf' => hf (hf'.congr h.symm))]

lemma dHol_comp (hg : HolAt g (f x)) (hf : HolAt f x) :
    dHol (fun t => g (f t)) x = (dHol g (f x)).comp (dHol f x) := by
  refine LinearMap.ext fun v => Tg.ext fun u hu => ?_
  have h : HolAt (fun t => g (f t)) x := hg.comp hf
  rw [dHol_eval h v hu, LinearMap.comp_apply, dHol_eval hg _ hu,
    dHol_eval hf v (hu.comp hg)]
  rfl

lemma dHol'_comp (hg : HolAt g y) (hf : HolAt f x) (ef : f x = y) (eg : g y = z) :
    dHol' (g ∘ f) (show g (f x) = z by rw [ef, eg]) = (dHol' g eg).comp (dHol' f ef) := by
  subst y z
  exact dHol_comp hg hf

lemma dHol_dHol (hg : HolAt g (f x)) (hf : HolAt f x) (v : Tg x) :
    dHol g (f x) (dHol f x v) = dHol (fun t => g (f t)) x v := by rw [dHol_comp hg hf]; rfl

lemma dHol'_dHol' (hg : HolAt g y) (hf : HolAt f x)
    (ef : f x = y) (eg : g y = z) (v : Tg x) :
    dHol' g eg (dHol' f ef v) = dHol' (fun t => g (f t)) (by rw [ef, eg]) v := by
  subst y z
  exact dHol_dHol hg hf v

lemma dHol'_leftInverse {g : Y → X} (hg : HolAt g y) (hf : HolAt f x)
    (h : g ∘ f =ᶠ[𝓝 x] id) (ef : f x = y) (eg : g y = x) :
    LeftInverse (dHol' g eg) (dHol' f ef) := by
  intro v
  rw [dHol'_dHol' hg hf]
  change (fun t => g (f t)) =ᶠ[𝓝 x] id at h
  rw [dHol'_congr (y := x) (f' := fun t => t) h (e' := rfl), dHol'_rfl, dHol_id']
  rfl

lemma injective_dHol'_iff (f : X → Y) (ef : f x = y) :
    Injective (dHol' f ef) ↔ Injective (dHol f x) := by subst y; rfl

lemma surjective_dHol'_iff (f : X → Y) (ef : f x = y) :
    Surjective (dHol' f ef) ↔ Surjective (dHol f x) := by subst y; rfl

lemma bijective_dHol'_iff (f : X → Y) (ef : f x = y) :
    Bijective (dHol' f ef) ↔ Bijective (dHol f x) := by subst y; rfl

end dHol

section make

variable (d : (X → ℂ) → ℂ)
  (hadd : ∀ f g, HolAt f x → HolAt g x →
    d (fun y => f y + g y) = d f + d g)
  (hmul : ∀ f g, HolAt f x → HolAt g x →
    d (fun y => f y * g y) = f x * d g + g x * d f)
  (hc : ∀ c, d (fun _ => c) = 0)
  (hcongr : ∀ f g, HolAt f x → f =ᶠ[𝓝 x] g → d f = d g)

def Tg.mk : Tg x := RingHom.Tangent.mk (fun a => d a.rep)
  (fun a b => by
    rw [← hadd _ _ a.holAt_rep b.holAt_rep]
    refine hcongr _ _ (a+b).holAt_rep
      ((holGerm_eq_iff (a+b).holAt_rep (a.holAt_rep.add b.holAt_rep)).mp ?_)
    rw [holGerm_add a.holAt_rep b.holAt_rep]
    simp)
  (fun a b => by
    refine (hcongr _ _ (a*b).holAt_rep ?_).trans
      ((hmul _ _ a.holAt_rep b.holAt_rep).trans (by rw [a.rep_self, b.rep_self]; rfl))
    refine (holGerm_eq_iff (a*b).holAt_rep (a.holAt_rep.mul b.holAt_rep)).mp ?_
    rw [holGerm_mul a.holAt_rep b.holAt_rep]
    simp)
  (fun c => by
    refine (hcongr _ _ (HolOs.holAt_rep _) ?_).trans (hc c)
    rw [← holGerm_const]
    exact rep_holGerm regAt_const)

lemma Tg.mk_eval {f} (hf : HolAt f x) :
    (Tg.mk d hadd hmul hc hcongr).eval f = d f :=
  hcongr _ _ (HolOs.holAt_rep _) (rep_holGerm hf)

end make

section model

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [Plots E] [IsHolModel E]
  [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [Plots F] [IsHolModel F]
  [FiniteDimensional ℂ F]
  {a : E}

def tgDirection (a : E) : E →ₗ[ℂ] Tg a where
  toFun d := Tg.mk (fun f => fderiv ℂ f a d)
    (fun _ _ hf hg => by
      rw [fderiv_fun_add hf.analyticAt.differentiableAt hg.analyticAt.differentiableAt]; rfl)
    (fun _ _ hf hg => by
      rw [fderiv_fun_mul hf.analyticAt.differentiableAt hg.analyticAt.differentiableAt]; rfl)
    (by simp)
    (fun _ _ _ h => by rw [h.fderiv_eq])
  map_add' d d' := RingHom.Tangent.ext fun g => map_add (fderiv ℂ g.rep a) d d'
  map_smul' c d := RingHom.Tangent.ext fun g => map_smul (fderiv ℂ g.rep a) c d

lemma tgDirection_eval (d : E) {f : E → ℂ} (hf : HolAt f a) :
    (tgDirection a d).eval f = fderiv ℂ f a d := Tg.mk_eval _ _ _ _ _ hf

lemma Tg.eval_fun {ι : Type} [Fintype ι] (v : Tg x) {u : ι → X → ℂ} (hu : ∀ i, HolAt (u i) x)
    {f : (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (fun i => u i x)) :
    v.eval (fun y => f (fun i => u i y)) =
      fderiv ℂ f (fun i => u i x) (fun i => v.eval (u i)) := by
  have h : HolRing.value ∘ (fun i => holGerm x (u i)) = (fun i => u i x) :=
    funext fun i => value_holGerm (hu i)
  rw [eval, ← op_holGerm hu _ hf, HolRing.tangent_op v (by rw [h]; exact hf), h]
  rfl

lemma Tg.ext_coords {ι : Type} [Fintype ι] (e : E ≃L[ℂ] (ι → ℂ))
    {v w : Tg a} (h : ∀ i, v.eval (fun t => e t i) = w.eval (fun t => e t i)) : v = w := by
  refine Tg.ext fun f hf => ?_
  let u i t := e t i
  have hu i : HolAt (u i) a := (regAt_apply i).comp (regAt_cle e)
  let g := f ∘ e.symm
  have hg : AnalyticAt ℂ g (e a) := hf.analyticAt.comp_of_eq (e.symm.analyticAt _) (by simp)
  have he : f = fun t => g (fun i => u i t) := by ext t; simp [g, u]
  rw [he, v.eval_fun hu hg, w.eval_fun hu hg]
  exact congrArg _ (funext h)

lemma tgDirection_eval_clm (d : E) (l : E →L[ℂ] ℂ) :
    (tgDirection a d).eval l = l d := by
  rw [tgDirection_eval d (regAt_clm l), l.fderiv]

omit [NormedSpace ℝ E] [Plots E] [IsHolModel E] in
private lemma clm_ext {x y : E} (h : ∀ l : E →L[ℂ] ℂ, l x = l y) : x = y :=
  (Module.finBasis ℂ E).ext_elem fun i => h (((Module.finBasis ℂ E).coord i).toContinuousLinearMap)

lemma bijective_tgDirection (a : E) : Bijective (tgDirection a) := by
  constructor
  · intro d d' h
    apply clm_ext
    intro l
    rw [← tgDirection_eval_clm (a := a), h, tgDirection_eval_clm]
  · intro v
    let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
    let z i := v.eval (fun t => e t i)
    refine ⟨e.symm z, Tg.ext_coords e fun i => ?_⟩
    exact (tgDirection_eval_clm (e.symm z)
      ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)).trans
        (congrFun (e.apply_symm_apply z) i)

/-- Identification of tangent vectors with ordinary vectors in model spaces. -/
def tgModel (a : E) : Tg a ≃ₗ[ℂ] E :=
  (LinearEquiv.ofBijective _ (bijective_tgDirection a)).symm

@[simp] lemma tgDirection_eq (a d : E) :
    tgDirection a d = (tgModel a).symm d := rfl

lemma tgModel_symm_eval (d : E) {f : E → ℂ} (hf : HolAt f a) :
    ((tgModel a).symm d).eval f = fderiv ℂ f a d :=
  tgDirection_eval d hf

lemma Tg.eval_eq (v : Tg a) {f : E → ℂ} (hf : HolAt f a) :
    v.eval f = fderiv ℂ f a (tgModel a v) := by
  rw [← tgModel_symm_eval _ hf, LinearEquiv.symm_apply_apply]

@[simp] lemma Tg.eval_clm (v : Tg a) (l : E →L[ℂ] ℂ) :
    v.eval l = l (tgModel a v) := by rw [v.eval_eq (regAt_clm l), l.fderiv]

def derHol (f : X → E) (x : X) : Tg x →ₗ[ℂ] E :=
  (tgModel _).toLinearMap.comp (dHol f x)

lemma derHol_of_not {f : X → E} (h : ¬ HolAt f x) : derHol f x = 0 := by
  rw [derHol, dHol_of_not h, LinearMap.comp_zero]

lemma tgModel_dHol (f : X → E) (v : Tg x) :
    tgModel _ (dHol f x v) = derHol f x v := rfl

lemma tgModel_dHol' (f : X → E) (e : f x = a) (v : Tg x) :
    tgModel _ (dHol' f e v) = derHol f x v := by subst a; rfl

lemma dHol_eq (f : X → E) (v : Tg x) :
    dHol f x v = (tgModel _).symm (derHol f x v) := by rw [← tgModel_dHol]; simp

lemma dHol'_eq (f : X → E) (e : f x = a) (v : Tg x) :
    dHol' f e v = (tgModel _).symm (derHol f x v) := by subst a; exact dHol_eq ..

lemma clm_derHol {f : X → E} (hf : HolAt f x) (l : E →L[ℂ] ℂ) (v : Tg x) :
    l (derHol f x v) = v.eval (fun t => l (f t)) := by
  rw [← tgModel_dHol, ← Tg.eval_clm]
  exact dHol_eval hf v (regAt_clm l)

@[simp]
lemma derHol_scalar (f : X → ℂ) (v : Tg x) :
    derHol f x v = v.eval f := by
  by_cases hf : HolAt f x
  · exact clm_derHol hf (.id ℂ ℂ) v
  · rw [derHol_of_not hf, v.eval_of_not hf]; rfl

lemma derHol_congr {f g : X → E} (h : f =ᶠ[𝓝 x] g) :
    derHol f x = derHol g x := by
  refine LinearMap.ext fun v => ?_
  rw [← tgModel_dHol' f h.eq_of_nhds, dHol'_congr h (e' := rfl)]
  rfl

lemma derHol_dHol {f : X → Y} {g : Y → E} (hg : HolAt g (f x)) (hf : HolAt f x) (v : Tg x) :
    derHol g (f x) (dHol f x v) = derHol (fun t => g (f t)) x v := by
  rw [← tgModel_dHol, dHol_dHol hg hf]
  rfl

lemma derHol_dHol' {f : X → Y} {g : Y → E} (hg : HolAt g y) (hf : HolAt f x)
    (e : f x = y) (v : Tg x) :
    derHol g y (dHol' f e v) = derHol (fun t => g (f t)) x v := by
  subst y
  exact derHol_dHol hg hf v

lemma derHol_comp {f : X → Y} {g : Y → E} (hg : HolAt g (f x)) (hf : HolAt f x) :
    derHol (fun t => g (f t)) x = (derHol g (f x)).comp (dHol f x) :=
  LinearMap.ext fun v => (derHol_dHol hg hf v).symm

lemma derHol_eq {f : E → F} (hf : HolAt f a) (v : Tg a) :
    derHol f a v = fderiv ℂ f a (tgModel a v) := by
  refine clm_ext fun l => ?_
  rw [clm_derHol hf]
  change v.eval (l ∘ f) = _
  rw [v.eval_eq ((regAt_clm l).comp hf),
    (l.hasFDerivAt.comp a hf.analyticAt.differentiableAt.hasFDerivAt).fderiv]
  rfl

lemma derHol_tgModel_symm {f : E → F} (hf : HolAt f a) (d : E) :
    derHol f a ((tgModel a).symm d) = fderiv ℂ f a d := by rw [derHol_eq hf]; simp

lemma derHol_fun {f : X → E} {g : E → F} (hg : HolAt g (f x)) (hf : HolAt f x) (v : Tg x) :
    derHol (fun t => g (f t)) x v = fderiv ℂ g (f x) (derHol f x v) := by
  rw [← derHol_dHol hg hf, derHol_eq hg, tgModel_dHol]

lemma Tg.eval_comp {f : X → E} {g : E → ℂ} (v : Tg x) (hg : HolAt g (f x)) (hf : HolAt f x) :
    v.eval (fun t => g (f t)) = fderiv ℂ g (f x) (derHol f x v) := by
  rw [← derHol_scalar, derHol_fun hg hf]

lemma derHol_clm (l : E →L[ℂ] F) {f : X → E} (hf : HolAt f x) (v : Tg x) :
    derHol (fun t => l (f t)) x v = l (derHol f x v) := by
  rw [derHol_fun (regAt_clm l) hf, l.fderiv]

@[simp] lemma derHol_const (x : X) (a : E) : derHol (fun _ => a) x = 0 := by
  rw [derHol, dHol_const, LinearMap.comp_zero]

@[simp] lemma derHol_id (a : E) : derHol id a = (tgModel a).toLinearMap := by
  rw [derHol, dHol_id]; rfl

@[simp] lemma derHol_id' (a : E) : derHol (fun t => t) a = (tgModel a).toLinearMap :=
  derHol_id _

lemma derHol_fst {f : X → E × F} (hf : HolAt f x) (v : Tg x) :
    (derHol f x v).1 = derHol (fun t => (f t).1) x v :=
  (derHol_clm (.fst ℂ E F) hf v).symm

lemma derHol_snd {f : X → E × F} (hf : HolAt f x) (v : Tg x) :
    (derHol f x v).2 = derHol (fun t => (f t).2) x v :=
  (derHol_clm (.snd ℂ E F) hf v).symm

lemma derHol_prodMk {f : X → E} {g : X → F} (hf : HolAt f x) (hg : HolAt g x) (v : Tg x) :
    derHol (fun t => (f t, g t)) x v = (derHol f x v, derHol g x v) :=
  Prod.ext (derHol_fst (hf.prodMk hg) v) (derHol_snd (hf.prodMk hg) v)

lemma derHol_apply {ι : Type*} [Fintype ι] {f : X → ι → E} (hf : HolAt f x) (v : Tg x) (i : ι) :
    derHol f x v i = derHol (fun t => f t i) x v :=
  (derHol_clm (.proj i) hf v).symm

lemma derHol_add {f g : X → E} (hf : HolAt f x) (hg : HolAt g x) (v : Tg x) :
    derHol (fun t => f t + g t) x v = derHol f x v + derHol g x v := by
  have eq := derHol_clm ((ContinuousLinearMap.fst ℂ E E) + .snd ℂ E E) (hf.prodMk hg) v
  rw [derHol_prodMk hf hg] at eq
  exact eq

lemma derHol_sub {f g : X → E} (hf : HolAt f x) (hg : HolAt g x) (v : Tg x) :
    derHol (fun t => f t - g t) x v = derHol f x v - derHol g x v := by
  have eq := derHol_clm ((ContinuousLinearMap.fst ℂ E E) - .snd ℂ E E) (hf.prodMk hg) v
  rw [derHol_prodMk hf hg] at eq
  exact eq

lemma injective_derHol_iff (f : X → E) (x : X) :
    Injective (derHol f x) ↔ Injective (dHol f x) :=
  (tgModel (f x)).injective.of_comp_iff (dHol f x)

lemma surjective_derHol_iff (f : X → E) (x : X) :
    Surjective (derHol f x) ↔ Surjective (dHol f x) :=
  Surjective.of_comp_iff' (tgModel (f x)).bijective (dHol f x)

lemma bijective_derHol_iff (f : X → E) (x : X) :
    Bijective (derHol f x) ↔ Bijective (dHol f x) :=
  and_congr (injective_derHol_iff ..) (surjective_derHol_iff ..)

lemma derHol_eq_comp {f : E → F} (hf : HolAt f a) :
    derHol f a = (fderiv ℂ f a).toLinearMap.comp (tgModel a).toLinearMap :=
  LinearMap.ext (derHol_eq hf)

lemma injective_dHol_iff_fderiv {f : E → F} (hf : HolAt f a) :
    Injective (dHol f a) ↔ Injective (fderiv ℂ f a) := by
  rw [← injective_derHol_iff, derHol_eq_comp hf]
  exact Injective.of_comp_iff' (fderiv ℂ f a) (tgModel a).bijective

lemma surjective_dHol_iff_fderiv {f : E → F} (hf : HolAt f a) :
    Surjective (dHol f a) ↔ Surjective (fderiv ℂ f a) := by
  rw [← surjective_derHol_iff, derHol_eq_comp hf]
  exact Surjective.of_comp_iff (fderiv ℂ f a) (tgModel a).surjective

lemma bijective_dHol_iff_fderiv {f : E → F} (hf : HolAt f a) :
    Bijective (dHol f a) ↔ Bijective (fderiv ℂ f a) :=
  and_congr (injective_dHol_iff_fderiv hf) (surjective_dHol_iff_fderiv hf)

end model

end OAI.NumberTheory.Transcendence.Analytic
