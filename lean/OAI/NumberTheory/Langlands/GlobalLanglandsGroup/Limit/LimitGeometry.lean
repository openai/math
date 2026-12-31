module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Correlation
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
import OAI.NumberTheory.Langlands.MGL.Maps

/-!
# Geometry for limit multiplicity

We aim at correlations at a finite and the infinite place. We always work modulo
the real split center; hence the infinite-place correlations are only prescribed
on the determinant-norm shell. The shell is a direct factor since the center splits
the determinant norm. We also include an auxiliary finite place (to force cuspidality).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit

open Langlands

open _root_.NumberField Langlands.MGL Poincare _root_.MeasureTheory

variable (p : FinPlace ℚ) (w : InfinitePlace ℚ) (q : FinPlace ℚ)

abbrev A := MGL 2 (Adele ℚ)
abbrev Γ := MGL 2 ℚ
abbrev G : Subgroup A := logDet.ker

lemma lc : LocallyCompactSpace G :=
  (isClosed_eq continuous_logDet continuous_const).locallyCompactSpace

/-- Pass to determinant-norm quotient representative. -/
def c : A →ₜ* G where
  toFun x := ⟨centered x, logDet_centered _⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := continuous_centered.subtype_mk _

lemma c_coe (x : G) : c x.val = x :=
  Subtype.ext (centered_of_detNorm (logDet_eq_one.mp x.property))

lemma c_split (t) : c (split 2 ℚ t) = 1 :=
  Subtype.ext (centered_split _)

lemma eval_c (x) : eval p.toPlace (c x).val = eval p.toPlace x := by
  change eval _ (centered x) = _
  rw [centered_apply, map_mul, eval_split_finite, one_mul]

lemma single_eval (x : A) (h : ∀ p : FinPlace ℚ, eval p.toPlace x = 1) :
    single w.toPlace (eval w.toPlace x) = x := by
  apply ext_eval
  rintro (p|v)
  · exact (eval_single_of_ne (show p.toPlace ≠ w.toPlace by intro e; cases e) _).trans
      (h _).symm
  · have := Subsingleton.elim v w
    subst v
    exact eval_single ..

lemma shell_eval (x : MGL 2 w.Comp) :
    eval w.toPlace (c (single w.toPlace x)).val ∈ shell w := by
  let y := c (single w.toPlace x)
  have h (p : FinPlace ℚ) : eval p.toPlace y.val = 1 :=
    (eval_c p _).trans (eval_single_of_ne (show p.toPlace ≠ w.toPlace by intro e; cases e) _)
  change detNorm (eval w.toPlace y.val) = 1
  rw [← detNorm_single w.toPlace, single_eval w _ h]
  exact logDet_eq_one.mp y.property

def normalize : MGL 2 w.Comp →ₜ* shell w where
  toFun x := ⟨_, shell_eval w x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  continuous_toFun := ((continuous_eval _).comp
    (continuous_subtype_val.comp (c.continuous.comp (MGL.continuous_single _)))).subtype_mk _

lemma normalize_coe (x : shell w) : normalize w x.val = x := by
  refine Subtype.ext ?_
  change eval _ (centered (single w.toPlace _)) = _
  rw [centered_of_detNorm, eval_single]
  rw [detNorm_single]
  exact x.property

lemma normalize_split (t) : normalize w (eval w.toPlace (split 2 ℚ t)) = 1 := by
  refine Subtype.ext ?_
  change eval _ (c (single w.toPlace _)).val = 1
  rw [single_eval, c_split]
  · exact map_one _
  · exact fun p ↦ eval_split_finite p _

lemma normalize_c (x) :
    normalize w (eval w.toPlace (c x).val) = normalize w (eval w.toPlace x) := by
  change normalize w (eval _ (centered x)) = _
  rw [centered_apply, map_mul, map_mul, normalize_split, one_mul]

abbrev H := (MGL 2 p.Comp × shell w) × MGL 2 q.Comp

def ev : G →ₜ* MGL 2 p.Comp where
  __ := (eval p.toPlace).comp G.subtype
  continuous_toFun := (continuous_eval _).comp continuous_subtype_val

def pr : G →ₜ* H p w q where
  toFun x := ((eval p.toPlace x.val, normalize w (eval w.toPlace x.val)), eval q.toPlace x.val)
  map_one' := by simp
  map_mul' _ _ := by simp
  continuous_toFun :=
    (((continuous_eval _).comp continuous_subtype_val).prodMk
      ((normalize w).continuous.comp ((continuous_eval _).comp continuous_subtype_val))).prodMk
      ((continuous_eval _).comp continuous_subtype_val)

def assemble (a : H p w q) : A :=
  single p.toPlace a.1.1 * single w.toPlace a.1.2.val * single q.toPlace a.2

lemma neq : p.toPlace ≠ w.toPlace := by intro h; cases h

variable {p q}

lemma finite_ne (h : p ≠ q) : p.toPlace ≠ q.toPlace := mt Place.finite.inj h

lemma eval_p (h : p ≠ q) (a : H p w q) : eval p.toPlace (assemble p w q a) = a.1.1 := by
  rw [assemble, map_mul, map_mul, eval_single, eval_single_of_ne (neq p w),
    eval_single_of_ne (finite_ne h), mul_one, mul_one]

lemma eval_q (h : p ≠ q) (a : H p w q) : eval q.toPlace (assemble p w q a) = a.2 := by
  rw [assemble, map_mul, map_mul, eval_single_of_ne (finite_ne h.symm),
    eval_single_of_ne (neq q w), eval_single, one_mul, one_mul]

lemma eval_w (a : H p w q) : eval w.toPlace (assemble p w q a) = a.1.2.val := by
  rw [assemble, map_mul, map_mul, eval_single_of_ne (neq p w).symm, eval_single,
    eval_single_of_ne (neq q w).symm, one_mul, mul_one]

lemma eval_r (a : H p w q) {r : FinPlace ℚ} (hp : r ≠ p) (hq : r ≠ q) :
    eval r.toPlace (assemble p w q a) = 1 := by
  rw [assemble, map_mul, map_mul, eval_single_of_ne (finite_ne hp),
    eval_single_of_ne (neq r w), eval_single_of_ne (finite_ne hq), one_mul, one_mul]

lemma assemble_mul (h : p ≠ q) (a b : H p w q) :
    assemble p w q (a * b) = assemble p w q a * assemble p w q b := by
  apply ext_eval
  rintro (r|v)
  · change eval r.toPlace _ = eval r.toPlace _
    rw [map_mul]
    rcases eq_or_ne r p with rfl|hp
    · simp only [eval_p w h]; rfl
    rcases eq_or_ne r q with rfl|hq
    · simp only [eval_q w h]; rfl
    simp only [eval_r w _ hp hq, one_mul]
  · have := Subsingleton.elim v w
    subst v
    change eval w.toPlace _ = eval w.toPlace _
    rw [map_mul, eval_w, eval_w, eval_w]
    rfl

def inc (h : p ≠ q) : H p w q →ₜ* G where
  toFun a := c (assemble p w q a)
  map_one' := by simp [assemble]
  map_mul' _ _ := by rw [assemble_mul w h, map_mul]
  continuous_toFun := c.continuous.comp
    ((((MGL.continuous_single _).comp continuous_fst.fst).mul
      ((MGL.continuous_single _).comp (continuous_subtype_val.comp continuous_fst.snd))).mul
        ((MGL.continuous_single _).comp continuous_snd))

lemma pr_inc (h : p ≠ q) (a) : pr p w q (inc w h a) = a := by
  change ((eval _ (c (assemble p w q a)).val,
    normalize _ (eval _ (c (assemble p w q a)).val)), eval _ (c (assemble p w q a)).val) = _
  rw [eval_c, normalize_c, eval_c, eval_p w h, eval_w, normalize_coe, eval_q w h]

def rat : Γ →* G := c.toMonoidHom.comp MGL.rat

lemma detects (r : FinPlace ℚ) (γ : Γ) (h : ev r (rat γ) = 1) : γ = 1 := by
  change eval r.toPlace (c (MGL.rat γ)).val = 1 at h
  rw [eval_c, eval_rat] at h
  apply Units.ext
  ext i j
  apply (algebraMap ℚ r.Comp).injective
  exact congrArg (fun g ↦ g.val i j) (h.trans (map_one (MGL.map (algebraMap ℚ r.Comp))).symm)

def Discrete : Prop :=
  ∀ S : Set G, IsCompact S → (rat ⁻¹' S).Finite

lemma discrete_of
    (hf : ∀ S : Set A, IsCompact S → (MGL.rat ⁻¹' S).Finite)
    (h : ∀ γ : Γ, detNorm (MGL.rat γ) = 1) : Discrete := by
  intro S hS
  refine (hf _ (hS.image continuous_subtype_val)).subset ?_
  exact fun γ hγ ↦ ⟨rat γ, hγ, centered_of_detNorm (h _)⟩

def setting (hd : Discrete) (h : p ≠ q) {r : FinPlace ℚ} (hp : r ≠ p) (hq : r ≠ q) :
    Setting Γ G (H p w q) (MGL 2 r.Comp) where
  rat := rat
  discrete := hd
  pr := pr p w q
  inc := inc w h
  split := pr_inc w h
  away := ev r
  away_inc a := (eval_c r _).trans (eval_r w a hp hq)
  detects := detects r

local notation "μ" => autoMeasure 2 ℚ

def mean (f : G → ℂ) : ℂ := ∫ x, f (c x) ∂μ

variable [IsFiniteMeasure (autoMeasure 2 ℚ)]

lemma auto (f : G → ℂ) (hf : Automorphic rat f) :
    IsAutoL2 (fun x ↦ f (c x)) := by
  have hc := hf.cont.comp c.continuous
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hc, fun γ x ↦ by rw [map_mul]; exact hf.left γ _,
    fun t x ↦ by rw [map_mul, c_split, one_mul],
    .of_bound hc.aestronglyMeasurable C (Filter.Eventually.of_forall fun _ ↦ hC _)⟩

lemma integral_mean {f : G → ℂ} (hf : Automorphic rat f) :
    Integrable (fun x ↦ f (c x)) μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact .of_bound (hf.cont.comp c.continuous).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ ↦ hC _)

lemma mean_re {f : G → ℂ} (hf : Automorphic rat f) :
    (mean f).re = ∫ x, (f (c x)).re ∂μ :=
  (integral_re (integral_mean hf)).symm

def Right : Prop :=
  ∀ φ : A → ℂ, IsAutoL2 φ → ∀ a, (∫ x, φ (x * a) ∂μ) = ∫ x, φ x ∂μ

lemma isMean [(μ).IsOpenPosMeasure] (hr : Right) : Mean rat mean where
  add hf hg := integral_add (integral_mean hf) (integral_mean hg)
  smul _ z := integral_const_mul z _
  mono hf hg h := by
    rw [mean_re hf, mean_re hg]
    exact integral_mono (integral_mean hf).re (integral_mean hg).re (fun _ ↦ h _)
  pos hf h hpos := by
    rw [mean_re hf]
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1)
      (Complex.continuous_re.comp (hf.cont.comp c.continuous))
      (integral_mean hf).re (fun _ ↦ h _) ?_
    simpa only [Function.comp_apply, map_one] using hpos.ne'
  right {f} hf a := by
    have e := hr _ (auto f hf) a.val
    simp only [map_mul, c_coe] at e
    exact e

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
