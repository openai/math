import OAI.RepresentationTheory.Graded.DilationActions

/-!
The cobar differential on the free graded algebra of normalized forms.
-/

/-! Algebra of forms of a coordinate group. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {L : Grading ℂ V} {M : Grading ℂ W}

def shiftGrading (L : Grading ℂ V) (k : Degree) : Grading ℂ V where
  proj i := L.proj (i-k)
  proj_idempotent i := L.proj_idempotent _
  proj_orthogonal i j x h := L.proj_orthogonal _ _ x (by simpa)
  spans p a s := L.spans p a fun i x hx => s (i+k) x (by simpa)

theorem mem_shiftGrading {i k : Degree} {x : V} :
    x ∈ (shiftGrading L k).component i ↔ x ∈ L.component (i-k) := .rfl

theorem mem_shiftGrading_add {i k : Degree} {x : V} :
    x ∈ (shiftGrading L k).component (i+k) ↔ x ∈ L.component i := by simp [mem_shiftGrading]

theorem shift_shiftGrading {k : Degree} {f : V →ₗ[ℂ] W} :
    Shift L M k f ↔ Graded.PreservesDegree (shiftGrading L k) M f :=
  ⟨fun h i _ hx => by simpa using h (mem_shiftGrading.mp hx),
   fun h _ _ hx => h (mem_shiftGrading_add.mpr hx)⟩

theorem scale_shiftGrading (L : Grading ℂ V) (k : Degree) (z : GradingTorus) (x : V) :
    scale (shiftGrading L k) z x = character z k • scale L z x :=
  shift_iff.mp (show Shift L (shiftGrading L k) k LinearMap.id from
    fun _ _ h => mem_shiftGrading_add.mpr h) z x

theorem section_surj (f : V →ₗ[ℂ] W) (h : Function.Surjective f) :
    ∃ l : W →ₗ[ℂ] V, ∀ w, f (l w) = w := by
  obtain ⟨l, hl⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨l, LinearMap.congr_fun hl⟩

theorem factor_ker {U : Type} [AddCommGroup U] [Module ℂ U]
    {f : U →ₗ[ℂ] V} {g : U →ₗ[ℂ] W} (h : f.ker ≤ g.ker) :
    ∃ l : V →ₗ[ℂ] W, ∀ x, l (f x) = g x := by
  obtain ⟨r, hr⟩ := retract_inj f.range.subtype Subtype.val_injective
  obtain ⟨s, hs⟩ := section_surj f.rangeRestrict (by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩)
  refine ⟨g ∘ₗ s ∘ₗ r, fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show r (f x) = _ from hr (f.rangeRestrict x), ← sub_eq_zero, ← map_sub]
  apply h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrArg Subtype.val (hs (f.rangeRestrict x))

namespace DilationGroup
variable {N : Type} [Group N] (R : DilationGroup N) (p : Prop)

abbrev shifted := shiftGrading R.levels step

theorem shifted_odd : OnlyOdd R.shifted := by
  intro i x hx hn
  obtain ⟨n, e⟩ := R.within (mem_shiftGrading.mp hx) hn
  rw [sub_eq_iff_eq_add.mp e, signElement_add, signElement_loop, signElement_step, one_mul]

structure Normalized (l : R.O →ₗ[ℂ] V) : Prop where
  one : l 1 = 0
  mul (hp : p) (f g : R.O) :
    l (f*g) = ev 1 f • l g + ev 1 g • l f

/-- Relations on letters. -/
def generatorRelations : Submodule ℂ R.O := Submodule.span ℂ
  {x | x = 1 ∨ (p ∧ ∃ f g, x = f*g - (ev 1 f • g + ev 1 g • f))}

theorem normalized_iff (l : R.O →ₗ[ℂ] V) :
    R.Normalized p l ↔ R.generatorRelations p ≤ l.ker := by
  rw [generatorRelations, Submodule.span_le]
  constructor
  · rintro h _ (rfl|⟨hp,f,g,rfl⟩)
    · exact h.one
    · change l _ = 0
      simp [h.mul hp]
  · intro h
    refine ⟨h (Or.inl rfl), fun hp f g => ?_⟩
    have e : l _ = 0 := h (Or.inr ⟨hp, f, g, rfl⟩)
    simpa [sub_eq_zero] using e

variable {R p} in
theorem Normalized.post {l : R.O →ₗ[ℂ] V} (h : R.Normalized p l) (t : V →ₗ[ℂ] W) :
    R.Normalized p (t ∘ₗ l) where
  one := by simp [h.one]
  mul := by intro hp; simp [h.mul hp]

theorem generatorRelations_grSub : GradedSubspace R.shifted (R.generatorRelations p) := by
  intro z x hx
  rw [shifted, scale_shiftGrading]
  refine Submodule.smul_mem _ _ ?_
  suffices R.generatorRelations p ≤ (R.generatorRelations p).comap (scale R.levels z) from this hx
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨hp,f,g,rfl⟩)
  · change scale R.gra.toGrading z 1 ∈ R.generatorRelations p
    rw [R.gra.scale_unit]
    exact Submodule.subset_span (Or.inl rfl)
  · change scale R.levels z _ ∈ R.generatorRelations p
    rw [map_sub, map_add, map_smul, map_smul]
    refine Submodule.subset_span (Or.inr ⟨hp, scale R.levels z f, scale R.levels z g, ?_⟩)
    rw [ev_scale, ev_scale, map_one]
    congr 1
    exact R.gra.scale_mul z f g

private structure GeneratorModel where
  quotient : Type
  [add : AddCommGroup quotient]
  [module : Module ℂ quotient]
  grading : Grading ℂ quotient
  projection : R.O →ₗ[ℂ] quotient
  graded : Graded.PreservesDegree R.shifted grading projection
  surj : Function.Surjective projection
  ker : projection.ker = R.generatorRelations p

attribute [local instance] GeneratorModel.add GeneratorModel.module

private theorem generatorsModel_nonempty : Nonempty (GeneratorModel R p) :=
  ⟨{ quotient := R.O ⧸ R.generatorRelations p
     grading := (R.generatorRelations_grSub p).quot
     projection := (R.generatorRelations p).mkQ
     graded := (R.generatorRelations_grSub p).out
     surj := Submodule.mkQ_surjective _
     ker := Submodule.ker_mkQ _ }⟩

private def generatorModel : GeneratorModel R p := Classical.choice (generatorsModel_nonempty R p)

/-- The letter space. -/
def Generators := (generatorModel R p).quotient

instance : AddCommGroup (R.Generators p) := (generatorModel R p).add

instance : Module ℂ (R.Generators p) := (generatorModel R p).module

def generatorGrading : Grading ℂ (R.Generators p) := (generatorModel R p).grading

def generator : R.O →ₗ[ℂ] R.Generators p := (generatorModel R p).projection

theorem generator_graded : Graded.PreservesDegree R.shifted (R.generatorGrading p) (R.generator p) :=
  (generatorModel R p).graded

theorem generator_surj : Function.Surjective (R.generator p) :=
  (generatorModel R p).surj

theorem generator_ker : (R.generator p).ker = R.generatorRelations p :=
  (generatorModel R p).ker

theorem normalized_generator : R.Normalized p (R.generator p) := by
  rw [normalized_iff, generator_ker]

theorem generator_lift {i : Degree} {x : R.Generators p}
    (hx : x ∈ (R.generatorGrading p).component i) :
    ∃ f ∈ R.shifted.component i, R.generator p f = x :=
  (R.generator_graded p).lift (R.generator_surj p x) hx

theorem generator_odd : OnlyOdd (R.generatorGrading p) := by
  intro i x hx hn
  obtain ⟨f, hf, rfl⟩ := R.generator_lift p hx
  exact R.shifted_odd hf (fun e => hn (by rw [e, map_zero]))

variable {R p}

theorem Normalized.factor {l : R.O →ₗ[ℂ] V} (h : R.Normalized p l) :
    ∃ g : R.Generators p →ₗ[ℂ] V, ∀ f, g (R.generator p f) = l f :=
  factor_ker (by rw [generator_ker]; exact (R.normalized_iff p l).mp h)

variable (R p)

private structure FormModel where
  A : Type
  [ring : Ring A]
  [alg : _root_.Algebra ℂ A]
  mkLetter : R.Generators p →ₗ[ℂ] A
  freeFormAlgebra : FreeFormAlgebra p mkLetter

private theorem forms_nonempty : Nonempty (FormModel R p) := by
  by_cases h : p
  · rw [show p = True by simp [h]]
    exact ⟨{ A := ExteriorAlgebra ℂ (R.Generators True)
             mkLetter := ExteriorAlgebra.ι ℂ
             freeFormAlgebra := exteriorFreeFormAlgebra _ }⟩
  · rw [show p = False by simp [h]]
    exact ⟨{ A := TensorAlgebra ℂ (R.Generators False)
             mkLetter := TensorAlgebra.ι ℂ
             freeFormAlgebra := tensorFreeFormAlgebra _ }⟩

private def formModel : FormModel R p := Classical.choice (forms_nonempty R p)

def Form := (formModel R p).A

instance : Ring (R.Form p) := (formModel R p).ring

instance : Algebra ℂ (R.Form p) := (formModel R p).alg

def letter : R.Generators p →ₗ[ℂ] R.Form p := (formModel R p).mkLetter

theorem freeFormAlgebra : FreeFormAlgebra p (R.letter p) := (formModel R p).freeFormAlgebra

def algebraGrading : AlgebraGrading (R.Form p) :=
  (R.freeFormAlgebra p).gra (R.generatorGrading p)

abbrev formGrading : Grading ℂ (R.Form p) := (R.algebraGrading p).toGrading

theorem form_super (hp : p) : (R.algebraGrading p).Supercommutative :=
  (R.freeFormAlgebra p).super hp (R.generator_odd p)

theorem letter_graded : Graded.PreservesDegree (R.generatorGrading p) (R.formGrading p) (R.letter p) :=
  (R.freeFormAlgebra p).grade _

theorem letter_gen : Generates (R.letter p) := (R.freeFormAlgebra p).gen

/-- Universal twisting cochain. -/
def tau : R.O →ₗ[ℂ] R.Form p :=
  R.letter p ∘ₗ R.generator p

theorem tau_gen : Generates (R.tau p) := by
  have : Set.range (R.tau p) = Set.range (R.letter p) := by
    change Set.range (R.letter p ∘ R.generator p) = _
    rw [Set.range_comp, Set.range_eq_univ.mpr (R.generator_surj p), Set.image_univ]
  rw [Generates, this]
  exact R.letter_gen p

theorem tau_graded : Graded.PreservesDegree R.shifted (R.formGrading p) (R.tau p) :=
  (R.letter_graded p).comp (R.generator_graded p)

theorem tau_shift : Shift R.levels (R.formGrading p) step (R.tau p) :=
  shift_shiftGrading.mpr (R.tau_graded p)

theorem normalized_tau : R.Normalized p (R.tau p) :=
  (R.normalized_generator p).post (R.letter p)

@[simp] theorem tau_one : R.tau p 1 = 0 := (R.normalized_tau p).one

theorem tau_mul (hp : p) (f g : R.O) :
    R.tau p (f*g) = ev 1 f • R.tau p g + ev 1 g • R.tau p f :=
  (R.normalized_tau p).mul hp f g

theorem tau_scale (z : GradingTorus) (f : R.O) :
    scale (R.formGrading p) z (R.tau p f) = z.1.val • R.tau p (scale R.levels z f) := by
  rw [shift_iff.mp (R.tau_shift p), character_step]

theorem tau_flip (f : R.O) : flipSign (R.formGrading p) (R.tau p f) = -R.tau p f := by
  rw [flipSign, tau_scale, show scale _ minus f = f from R.flip f]
  simp [minus]

theorem tau_signElement (hp : p) (f : R.O) (x : R.Form p) :
    R.tau p f * x = flipSign (R.formGrading p) x * R.tau p f :=
  R.shifted_odd.comm (R.tau_graded p) (R.form_super p hp) f x

theorem tau_skew (hp : p) (f g : R.O) :
    R.tau p f * R.tau p g = -(R.tau p g * R.tau p f) := by
  rw [tau_signElement _ _ hp, tau_flip, neg_mul]

theorem tau_sq (hp : p) (f : R.O) : R.tau p f * R.tau p f = 0 :=
  (R.freeFormAlgebra p).sq hp _

variable {B : Type} [Ring B] [_root_.Algebra ℂ B]

theorem form_lift (l : R.O →ₗ[ℂ] B) (h : R.Normalized p l)
    (sq : p → ∀ f, l f * l f = 0) :
    ∃ g : R.Form p →ₐ[ℂ] B, ∀ f, g (R.tau p f) = l f := by
  obtain ⟨q, hq⟩ := h.factor
  have sq' : p → ∀ v, q v * q v = 0 := by
    intro hp v; obtain ⟨f, rfl⟩ := R.generator_surj p v
    rw [hq, sq hp]
  obtain ⟨g, hg⟩ := (R.freeFormAlgebra p).lifts q sq'
  exact ⟨g, fun f => (hg _).trans (hq f)⟩

def formLift (l : R.O →ₗ[ℂ] B) (h : R.Normalized p l)
    (sq : p → ∀ f, l f * l f = 0) : R.Form p →ₐ[ℂ] B :=
  (R.form_lift p l h sq).choose

@[simp] theorem formLift_tau (l : R.O →ₗ[ℂ] B) (h sq) (f : R.O) :
    R.formLift p l h sq (R.tau p f) = l f :=
  (R.form_lift p l h sq).choose_spec f

theorem form_maps_iff (S : AlgebraGrading B) (g : R.Form p →ₐ[ℂ] B) :
    (R.algebraGrading p).PreservesGrading S g ↔ Graded.PreservesDegree R.shifted S.toGrading
      (g.toLinearMap ∘ₗ R.tau p) :=
  (R.tau_gen p).maps_iff (R.tau_graded p) g

theorem form_skew {v : R.Form p →ₐ[ℂ] B} {S : AlgebraGrading B}
    (hv : (R.algebraGrading p).PreservesGrading S v) (hs : p → S.Supercommutative)
    {k : Degree} {l : R.O →ₗ[ℂ] B} (h : R.Normalized p l)
    (hl : Shift R.shifted S.toGrading k l) :
    ∃ d : R.Form p →ₗ[ℂ] B, (∀ f, d (R.tau p f) = l f) ∧
      Shift (R.formGrading p) S.toGrading k d ∧
      (∀ a b, d (a*b) = d a * v b + scale S.toGrading (signElement k) (v a) * d b) := by
  obtain ⟨q, hq⟩ := h.factor
  have gr : Shift (R.generatorGrading p) S.toGrading k q := by
    intro i x hx
    obtain ⟨f, hf, rfl⟩ := R.generator_lift p hx
    rw [hq]
    exact hl hf
  obtain ⟨d, e, hd, mul⟩ := (R.freeFormAlgebra p).skew (fun _ => R.generator_odd p) hv hs gr
  exact ⟨d, fun f => (e _).trans (hq f), hd, mul⟩

theorem form_extend_derivation {k : Degree} {l : R.O →ₗ[ℂ] R.Form p}
    (h : R.Normalized p l) (hl : Shift R.shifted (R.formGrading p) k l) :
    ∃ d, (R.algebraGrading p).IsGradedDerivation k d ∧ ∀ f, d (R.tau p f) = l f := by
  obtain ⟨d, e, hd, mul⟩ := R.form_skew p (R.algebraGrading p).maps_id (R.form_super p) h hl
  exact ⟨d, ⟨hd, mul⟩, e⟩

end DilationGroup

end

end OAI.RepresentationTheory.Graded

/-! Maurer-Cartan differential on forms. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DilationGroup
variable {N : Type} [Group N] (R : DilationGroup N) (p : Prop)
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Infinitesimal Leibniz formula on the product of two tables. -/
theorem Normalized.leibniz {R : DilationGroup N} {p : Prop} {A V W U X : Type}
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup X] [Module ℂ X]
    {l : R.O →ₗ[ℂ] A} (h : R.Normalized p l) (hp : p)
    {c : ι → R.O} {v : ι → V} {d : κ → R.O} {w : κ → W} {x : V} {y : W}
    (hc : ∑ i, ev 1 (c i) • v i = x) (hd : ∑ j, ev 1 (d j) • w j = y)
    (b : V →ₗ[ℂ] W →ₗ[ℂ] U) (pair : A →ₗ[ℂ] U →ₗ[ℂ] X) :
    ∑ ij : ι×κ, pair (l (c ij.1 * d ij.2)) (b (v ij.1) (w ij.2)) =
      ∑ i, pair (l (c i)) (b (v i) y) +
        ∑ j, pair (l (d j)) (b x (w j)) := by
  rw [add_comm, ← hc, ← hd]
  simp only [Fintype.sum_prod_type, h.mul hp, map_add, map_smul, map_sum,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]

private def cobarDifferentialMul : R.Form p →ₗ[ℂ] R.O →ₗ[ℂ] R.Form p where
  toFun a := LinearMap.mul ℂ _ a ∘ₗ R.tau p
  map_add' a b := LinearMap.ext fun _ => add_mul a b _
  map_smul' c a := LinearMap.ext fun _ => smul_mul_assoc c a _

private def cobarDifferential : R.O →ₗ[ℂ] R.Form p :=
  TensorProduct.lift (R.cobarDifferentialMul p ∘ₗ R.tau p) ∘ₗ R.regular.right.coact

private theorem cobarDifferential_eq {f : R.O} {c d : ι → R.O} (h : CoproductExpansion f c d) :
    R.cobarDifferential p f = ∑ i, R.tau p (c i) * R.tau p (d i) := by
  rw [cobarDifferential, LinearMap.comp_apply, (h.right_orbitExpansion R.regular).coact, map_sum]
  simp only [TensorProduct.lift.tmul]
  rfl

private theorem cobarDifferential_half (hp : p) {f : R.O} {c d : ι → R.O}
    (h : CoproductExpansion f c d)
    (g : R.O) :
    ∑ i, R.tau p (c i) * R.tau p (d i * g) =
      R.tau p f * R.tau p g + ev 1 g • R.cobarDifferential p f := by
  simp only [tau_mul _ _ hp, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    cobarDifferential_eq _ _ h, Finset.smul_sum]
  have hc := congrArg (R.tau p) h.counit_r
  rw [← hc, map_sum, Finset.sum_mul]
  simp only [map_smul, smul_mul_assoc]

private theorem normalized_cobarDifferential : R.Normalized p (R.cobarDifferential p) where
  one := by rw [R.cobarDifferential_eq p CoproductExpansion.one]; simp
  mul hp f g := by
    obtain ⟨ι, _, c, d, h⟩ := R.regular.coproductExpansion f
    obtain ⟨κ, _, a, b, h'⟩ := R.regular.coproductExpansion g
    rw [R.cobarDifferential_eq p (h.mul h')]
    refine ((R.normalized_tau p).leibniz hp h.counit_l h'.counit_l
      (LinearMap.mul ℂ _) (R.cobarDifferentialMul p)).trans ?_
    change ∑ i, R.tau p (c i) * R.tau p (d i * g) +
      ∑ j, R.tau p (a j) * R.tau p (f * b j) = _
    simp only [mul_comm f]
    rw [R.cobarDifferential_half p hp h, R.cobarDifferential_half p hp h', R.tau_skew p hp f g]
    abel

private theorem cobarDifferential_shift :
    Shift R.shifted (R.formGrading p) step (R.cobarDifferential p) := by
  intro i f hf
  by_cases hn : f = 0
  · rw [hn, map_zero]; exact Submodule.zero_mem _
  obtain ⟨n, e⟩ := R.within (mem_shiftGrading.mp hf) hn
  obtain ⟨ι, _, c, d, h, deg⟩ :=
    R.cop (e ▸ mem_shiftGrading.mp hf : f ∈ R.levels.component (loopDegree (n : ℕ)))
  rw [R.cobarDifferential_eq p h, sub_eq_iff_eq_add.mp e]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨a, b, h', hc, hd, _⟩ := deg j
  rw [h', Nat.cast_add, loop_add, add_right_comm (loopDegree _) (loopDegree _), add_assoc]
  exact (R.algebraGrading p).mul (R.tau_shift p hc) (R.tau_shift p hd)

private theorem exists_formDifferential :
    ∃ d, (R.algebraGrading p).IsGradedDerivation step d ∧ (∀ f, d (R.tau p f) =
        R.cobarDifferential p f) ∧
      ∀ x, d (d x) = 0 := by
  obtain ⟨d, hd, dt⟩ :=
    R.form_extend_derivation p (R.normalized_cobarDifferential p) (R.cobarDifferential_shift p)
  have prod (f g) :
      d (R.tau p f * R.tau p g) =
        R.cobarDifferential p f * R.tau p g - R.tau p f * R.cobarDifferential p g := by
    rw [hd.mul, dt, dt, signElement_step]
    change _ + flipSign (R.formGrading p) (R.tau p f) * _ = _
    rw [tau_flip, neg_mul, sub_eq_add_neg]
  refine ⟨d, hd, dt, hd.square_zero (R.tau_gen p) ?_⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨ι, _, a, b, c, h, ha, hb⟩ := R.regular.matrixCoefficients f
  rw [dt, R.cobarDifferential_eq p h, map_sum]
  simp only [prod, R.cobarDifferential_eq p (ha _), R.cobarDifferential_eq p (hb _),
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm, sub_self]

def form : DGAlgebra ℂ (R.Form p) :=
  (R.exists_formDifferential p).choose_spec.1.dg (R.exists_formDifferential p).choose_spec.2.2

theorem d_tau {f : R.O} {c d : ι → R.O} (h : CoproductExpansion f c d) :
    (R.form p).d (R.tau p f) = ∑ i, R.tau p (c i) * R.tau p (d i) :=
  ((R.exists_formDifferential p).choose_spec.2.1 f).trans (R.cobarDifferential_eq p h)

variable {B C : Type} [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]

/-- Twisting cochain to a DGA. -/
structure TwistingCochain (D : DGAlgebra ℂ B) (l : R.O →ₗ[ℂ] B) : Prop where
  shift : Shift R.levels D.toGrading step l
  one : l 1 = 0
  d {ι : Type} [Fintype ι] {f : R.O} {c e : ι → R.O} (h : CoproductExpansion f c e) :
    D.d (l f) = ∑ i, l (c i) * l (e i)

theorem twistingCochain_tau : R.TwistingCochain (R.form p) (R.tau p) where
  shift := R.tau_shift p
  one := R.tau_one p
  d := R.d_tau p

variable {R} {D : DGAlgebra ℂ B} {E : DGAlgebra ℂ C} {l : R.O →ₗ[ℂ] B}

theorem TwistingCochain.graded (h : R.TwistingCochain D l) :
    Graded.PreservesDegree R.shifted D.toGrading l :=
  shift_shiftGrading.mp h.shift

theorem TwistingCochain.flip (h : R.TwistingCochain D l) (f : R.O) :
    flipSign D.toGrading (l f) = -l f := by
  rw [flipSign, shift_iff.mp h.shift, show scale _ minus f = f from R.flip f]
  simp [minus]

theorem TwistingCochain.post (h : R.TwistingCochain D l) {g : B →ₐ[ℂ] C} (hg : IsDGMap D E g) :
    R.TwistingCochain E (g.toLinearMap ∘ₗ l) where
  shift := fun _ _ hf => hg.graded (h.shift hf)
  one := by simp [h.one]
  d hc := by simp [← hg.d, h.d hc]

theorem dmap_form_iff (g : R.Form p →ₐ[ℂ] B) :
    IsDGMap (R.form p) D g ↔ R.TwistingCochain D (g.toLinearMap ∘ₗ R.tau p) := by
  refine ⟨(R.twistingCochain_tau p).post, fun h =>
    IsDGMap.of_gen ((R.form_maps_iff p _ _).mpr h.graded) (R.tau_gen p) ?_⟩
  rintro _ ⟨f, rfl⟩
  obtain ⟨_, _, _, _, hc⟩ := R.regular.coproductExpansion f
  simpa [R.d_tau p hc] using (h.d hc).symm

theorem dmap_formLift (t : R.TwistingCochain D l) (h : R.Normalized p l)
    (sq : p → ∀ f, l f * l f = 0) :
    IsDGMap (R.form p) D (R.formLift p l h sq) := by
  rw [dmap_form_iff, show (R.formLift p l h sq).toLinearMap ∘ₗ R.tau p = l from
    LinearMap.ext (R.formLift_tau p l h sq)]
  exact t

variable {M : Type} [Group M] {S : DilationGroup M} {a : N →* M}
variable {p} {q : Prop}

theorem Normalized.pre {V : Type} [AddCommGroup V] [Module ℂ V]
    {l : R.O →ₗ[ℂ] V} (h : R.Normalized p l) (r : IsRegular R.O S.O a) (hs : q → p) :
    S.Normalized q (l ∘ₗ r.pull.toLinearMap) where
  one := by simp [h.one]
  mul hp := by simp [h.mul (hs hp)]

theorem TwistingCochain.intertwinesAlong (h : R.TwistingCochain D l) (ha : R.DilationMap S a) :
    S.TwistingCochain D (l ∘ₗ ha.reg.pull.toLinearMap) where
  shift := fun _ _ hf => h.shift (ha.pull hf)
  one := by simp [h.one]
  d hc := h.d (hc.pull a ha.reg)

namespace DilationMap

def formMap (h : R.DilationMap S a) (hs : q → p) : S.Form q →ₐ[ℂ] R.Form p :=
  S.formLift q _ ((R.normalized_tau p).pre h.reg hs) (fun hq _ => R.tau_sq p (hs hq) _)

@[simp] theorem formMap_tau (h : R.DilationMap S a) (hs : q → p) (f : S.O) :
    h.formMap hs (S.tau q f) = R.tau p (h.reg.pull f) :=
  by simp [formMap]

theorem dmap (h : R.DilationMap S a) (hs : q → p) :
    IsDGMap (S.form q) (R.form p) (h.formMap hs) :=
  dmap_formLift _ ((R.twistingCochain_tau p).intertwinesAlong h) _ _

end DilationMap

variable (R)

def projection : R.Form False →ₐ[ℂ] R.Form True :=
  (DilationMap.id R).formMap False.elim

@[simp] theorem projection_tau (f : R.O) :
    R.projection (R.tau False f) = R.tau True f :=
  (DilationMap.id R).formMap_tau _ f

theorem dmap_projection :
    IsDGMap (R.form False) (R.form True) R.projection :=
  (DilationMap.id R).dmap False.elim

end DilationGroup

end

end OAI.RepresentationTheory.Graded
