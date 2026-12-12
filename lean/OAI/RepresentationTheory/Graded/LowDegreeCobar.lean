import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
import OAI.RepresentationTheory.CurrentAlgebra.HomogeneousCocycles
import OAI.RepresentationTheory.Graded.MatrixCoefficients

/-!
A low-degree exactness criterion for comparison maps between complexes of matrix coefficients.
-/

/-! ## Adjoining an extension-obstruction column -/

namespace OAI.RepresentationTheory.Graded.CobarComparison

noncomputable section

open CurrentAlgebra
open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex
open scoped Classical

variable {O : CoordinateRing FreeGroupOnNonzeroMatrices} {n : ℕ}

/-- Scalar regularity of a tensor degree 2 word under point evaluation. -/
private lemma reg_pair (g : EquivariantCoordinates O) {a : g.dilationGroup.Form False}
    (ha : a ∈ Component g.dilationGroup False 2 n) :
    IsPolynomial (O.prod O)
      (fun p => evalTensorForm free [p.2, p.1] (g.free_arrow.formMap id a)) := by
  refine component_two g.positive ha (P := fun b =>
      IsPolynomial (O.prod O) (fun p => evalTensorForm free [p.2, p.1] (g.free_arrow.formMap id b)))
    ?_ ?_ ?_
  · simp only [map_zero]
    exact IsPolynomial.const _
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy
  · intro _ _ _ _ _ x _ y _
    rw [map_mul, DilationGroup.DilationMap.formMap_tau, DilationGroup.DilationMap.formMap_tau]
    refine ((((poly_ev x).comp IsRegular.snd).sub (IsPolynomial.const (ev 1 x))).mul
      (((poly_ev y).comp IsRegular.fst).sub (IsPolynomial.const (ev 1 y)))).congr fun p => ?_
    rw [evalTensorForm_pair, ev_removeConstant, ev_removeConstant]
    rfl

def RegularDefect (O : CoordinateRing FreeGroupOnNonzeroMatrices) (f : FreeGroupOnNonzeroMatrices →
      ℂ) :
    Prop :=
  IsPolynomial (O.prod O) (fun p => f (p.1 * p.2) - f p.2 - f p.1)

lemma regularDefect_of_d (g : EquivariantCoordinates O) {f : free.O}
    {a : g.dilationGroup.Form False} (ha : a ∈ Component g.dilationGroup False 2 n)
    (df : (free.form False).d (free.tau False f) = g.free_arrow.formMap id a) :
    RegularDefect O f.val := by
  refine ((reg_pair g ha).sub (IsPolynomial.const (ev 1 f))).congr fun p => ?_
  rw [← df, evalTensorForm_d_tau, add_sub_cancel_right]
  rfl

variable {ι : Type}

/-- Adjoin a family of functions. -/
abbrev adjoinCoefficients (O : CoordinateRing FreeGroupOnNonzeroMatrices)
    (f : ι → FreeGroupOnNonzeroMatrices → ℂ) :
    CoordinateRing FreeGroupOnNonzeroMatrices :=
  O ⊔ Algebra.adjoin ℂ (Set.range f)

lemma mem_adjoinCoefficients (O : CoordinateRing FreeGroupOnNonzeroMatrices)
    (f : ι → FreeGroupOnNonzeroMatrices → ℂ) (i : ι) :
    f i ∈ adjoinCoefficients O f :=
  (le_sup_right : Algebra.adjoin ℂ (Set.range f) ≤ adjoinCoefficients O f)
    (Algebra.subset_adjoin ⟨i, rfl⟩)

private lemma reg_adjoinCoefficients {X : Type} {P : CoordinateRing X}
    {u : X → FreeGroupOnNonzeroMatrices}
    {f : ι → FreeGroupOnNonzeroMatrices → ℂ} (h : IsRegular P O u)
    (h' : ∀ i, IsPolynomial P (fun x => f i (u x))) :
    IsRegular P (adjoinCoefficients O f) u := by
  change adjoinCoefficients O f ≤ P.comap (IsRegular.pre u)
  refine sup_le (@h) (Algebra.adjoin_le ?_)
  rintro _ ⟨i, rfl⟩
  change (fun x => f i (u x)) ∈ P
  exact IsPolynomial.scalar.mp (h' i)

private lemma wt_formula (hn : n ≠ 0) {f : free.O} (hf : f ∈ weightSpace free n) (t : ℂ)
    (x : FreeGroupOnNonzeroMatrices) :
    ev (dilation t x) f = t^n * ev x f := by
  by_cases h : t = 0
  · rw [h, dilation_zero, unit_weight free hn hf, zero_pow hn, zero_mul]
  · exact (mem_weight ..).mp hf (Units.mk0 t h) x

lemma good_adjoinCoefficients (g : EquivariantCoordinates O) (hn : n ≠ 0) {f : ι → free.O}
    (hf : ∀ i, f i ∈ weightSpace free n)
    (h : ∀ i, RegularDefect O (f i).val)
    (fr : ∀ a i, (fun x => (f i).val (conjugation a x)) ∈ adjoinCoefficients O
        (fun j => (f j).val)) :
    EquivariantCoordinates (adjoinCoefficients O (fun i => (f i).val)) := by
  let F : ι → FreeGroupOnNonzeroMatrices → ℂ := fun i => (f i).val
  let P := adjoinCoefficients O F
  have le : O ≤ P := le_sup_left
  have re : IsRegular P O (fun x => x) := reg_of_le le
  have po (i) : IsPolynomial P (F i) := IsPolynomial.scalar.mpr (mem_adjoinCoefficients O F i)
  change EquivariantCoordinates P
  exact {
    regular := {
      reg_mul := by
        have sq : IsRegular (P.prod P) (O.prod O) (fun p => p) :=
          (re.comp IsRegular.fst).pair (re.comp IsRegular.snd)
        refine reg_adjoinCoefficients (g.regular.reg_mul.comp sq) fun i => ?_
        refine ((((h i).comp sq).add ((po i).comp IsRegular.fst)).add
          ((po i).comp IsRegular.snd)).congr fun p => ?_
        rw [sub_add_cancel, sub_add_cancel]
      reg_inv := by
        have rev := g.regular.reg_inv.comp re
        refine reg_adjoinCoefficients rev fun i => ?_
        refine (((IsPolynomial.const (F i 1)).sub (po i)).sub
          ((h i).comp (rev.pair re))).congr fun x => ?_
        rw [inv_mul_cancel, sub_sub_cancel] }
    reg_dilation := by
      refine reg_adjoinCoefficients (g.reg_dilation.comp (IsRegular.fst.pair
            (re.comp IsRegular.snd))) fun i => ?_
      exact (((line_var.comp IsRegular.fst).pow n).mul ((po i).comp IsRegular.snd)).congr
        fun p => (wt_formula hn (hf i) p.1 p.2).symm
    le_free := sup_le g.le_free (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (f i).property))
    reg_conjugation := by
      refine reg_adjoinCoefficients (g.reg_conjugation.comp (IsRegular.fst.pair
            (re.comp IsRegular.snd))) fun i => ?_
      have joint := equivariantCoordinates_free.reg_conjugation (f i).property
      exact (CoordinateRing.curry joint).uncurry fun a => IsPolynomial.scalar.mpr (fr a i)
    polynomial_sumGenerators := g.polynomial_sumGenerators.mono le }

/-! ## Equivariance forces good frame -/

variable {B : Type} [Group B] {K : CoordinateRing B}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
  {C : Complex ℂ A} {ρ : RationalRep K A}

structure CobarMap (C : Complex ℂ A) (ρ : RationalRep K A) where
  identify : free.Form False →ₗ[ℂ] A
  chainCompatible : ChainCompatible (free.form False).toComplex C identify
  bij : Function.Bijective identify
  frame (a : G) : ∃ b, ∀ f,
    ρ b (identify (free.tau False f)) =
      identify (free.tau False ((free_conjugation a).pull f))

variable {X Y : MatrixModule K} (m : CobarMap C ρ)

private lemma span_test (z : X.hom Y ρ) (S : Submodule ℂ A)
    (h : ∀ i j, z.val i j ∈ S)
    (b : B) (i j) : ρ b (z.val i j) ∈ S := by
  have hm := (X.mem_hom Y).mp z.property b
  have e := congrArg (Entry.left (Y.m b⁻¹)) hm
  rw [← Entry.left_mul, Y.inv_mul, Entry.left_one] at e
  change Entry.map (ρ b) z.val i j ∈ S
  simp only [← e, Entry.left_apply, Entry.right_apply]
  exact S.sum_mem (fun k _ => S.smul_mem _ (S.sum_mem (fun l _ => S.smul_mem _ (h k l))))

namespace CobarMap

/-- Frame stability of the pointwise coefficient subspace, on an intertwining matrix of letters. -/
lemma conjugation_stable (z : X.hom Y ρ) (f : Y.indices → X.indices → free.O)
    (unit : ∀ i j, ev 1 (f i j) = 0)
    (letter : ∀ i j, m.identify (free.tau False (f i j)) = z.val i j)
    (S : Submodule ℂ (FreeGroupOnNonzeroMatrices → ℂ)) (h : ∀ i j, (f i j).val ∈ S)
    (a : G) (i j) : (fun x => (f i j).val (conjugation a x)) ∈ S := by
  let see : A →ₗ[ℂ] (FreeGroupOnNonzeroMatrices → ℂ) :=
    (LinearMap.pi fun x => evalTensorForm free [x]) ∘ₗ
      (LinearEquiv.ofBijective m.identify m.bij).symm.toLinearMap
  have read (u : free.O) (hu : ev 1 u = 0) : see (m.identify (free.tau False u)) = u.val := by
    funext x
    simp only [see, LinearMap.comp_apply, LinearMap.pi_apply,
      LinearEquiv.coe_coe, LinearEquiv.ofBijective_symm_apply_apply,
      evalTensorForm_tau, ev_removeConstant, hu, sub_zero]
    rfl
  obtain ⟨b, hb⟩ := m.frame a
  have hz (k l) : see (z.val k l) ∈ S := by
    rw [← letter, read _ (unit ..)]
    exact h k l
  have ht : see (ρ b (z.val i j)) ∈ S :=
    span_test z (S.comap see) hz b i j
  rw [← letter, hb, read] at ht
  · exact ht
  · change ev (conjugation a 1) (f i j) = 0
    rw [map_one, unit]

variable {z : Degree}

private lemma get {x} (hx : x ∈ C.component z) :
    ∃ u ∈ (free.form False).component z, m.identify u = x :=
  m.chainCompatible.grade.lift (m.bij.2 _) hx

include m

private lemma exact_two {x} (hx : x ∈ C.component (bidegree 2 n)) (dx : C.d x = 0) :
    ∃ y ∈ C.component (bidegree 1 n), C.d y = x := by
  obtain ⟨u, hu, rfl⟩ := m.get hx
  obtain ⟨f, hf, df⟩ := omega_exact hu (m.bij.1 (by rw [m.chainCompatible.d, dx, map_zero]))
  exact ⟨_, m.chainCompatible.grade (component_tau False hf), by rw [← m.chainCompatible.d, df]⟩

private lemma inject_one (hn : 1 < n) {x} (hx : x ∈ C.component (bidegree 1 n)) (dx : C.d x = 0) :
    x = 0 := by
  obtain ⟨u, hu, rfl⟩ := m.get hx
  obtain ⟨f, hf, rfl⟩ := component_one free_positive hu
  have : f = 0 := omega_injective admissibleCoordinates_free hn hf
    (m.bij.1 (((m.chainCompatible.d (free.tau False f)).trans dx).trans (map_zero m.identify).symm))
  rw [this, map_zero, map_zero]

variable {h : EquivariantComplex C ρ}

/-- Second cohomology vanishes in universal invariant matrices. -/
lemma exists_degree_one_primitive (hn : 1 < n)
    {x} (hx : x ∈ (X.cx Y h).component (bidegree 2 n)) (dx : (X.cx Y h).d x = 0) :
    ∃ y ∈ (X.cx Y h).component (bidegree 1 n), (X.cx Y h).d y = x := by
  let D := Entry.cx Y.indices X.indices C
  have closed (i j) : C.d (x.val i j) = 0 :=
    congrArg (fun z => z.val i j) dx
  choose w hw dw using fun i j => m.exact_two ((X.mem Y).mp hx i j) (closed i j)
  let t : Matrix Y.indices X.indices A := Matrix.of w
  have ht : t ∈ D.component (bidegree 1 n) := Entry.mem.mpr hw
  have dt : D.d t = x.val := Matrix.ext dw
  have inv : t ∈ X.hom Y ρ := by
    intro g
    have l := X.chainCompatible_conjugateAction Y h g
    have hm := Submodule.sub_mem _ (l.grade ht) ht
    have dm : D.d (X.conjugateAction Y ρ g t - t) = 0 := by
      rw [map_sub, ← l.d, dt, x.property g, sub_self]
    refine sub_eq_zero.mp (Matrix.ext fun i j =>
      m.inject_one hn (Entry.mem.mp hm i j) (congrArg (fun v => v i j) dm))
  exact ⟨⟨t, inv⟩, (X.mem Y).mpr hw, Subtype.ext dt⟩

variable (g : EquivariantCoordinates O)

def InImage (x : A) : Prop :=
  ∃ u, m.identify (g.free_arrow.formMap id u) = x

def EntriesInImage (x : X.hom Y ρ) : Prop :=
  ∀ i j, m.InImage g (x.val i j)

private lemma regularDefect {f : free.O} (hf : f ∈ weightSpace free n)
    (b : m.InImage g (C.d (m.identify (free.tau False f)))) :
    RegularDefect O f.val := by
  obtain ⟨u, e⟩ := b
  rw [← m.chainCompatible.d] at e
  have gr := component_d (component_tau False hf)
  obtain ⟨v, hv, ev⟩ := (g.free_arrow.dmap id).chainCompatible.grade.lift
    ⟨u, m.bij.1 e⟩ gr
  exact regularDefect_of_d g hv ev.symm

private lemma inImage_tau {f : free.O} (hf : f.val ∈ O) :
    m.InImage g (m.identify (free.tau False f)) :=
  ⟨g.dilationGroup.tau False ⟨f.val, hf⟩, congrArg m.identify (g.free_arrow.formMap_tau ..)⟩

/-- Descent of universally solved letter-matrix primitives. -/
lemma restore (hn : n ≠ 0) {x} (hx : x ∈ (X.cx Y h).component (bidegree 1 n))
    (filled : ∀ f : Y.indices → X.indices → free.O,
      (∀ i j, f i j ∈ weightSpace free n) →
      (∀ i j, m.identify (free.tau False (f i j)) = x.val i j) →
      EquivariantCoordinates (adjoinCoefficients O (fun p : Y.indices ×
            X.indices => (f p.1 p.2).val)) →
      ∀ i j, (f i j).val ∈ O)
    (b : m.EntriesInImage g ((X.cx Y h).d x)) :
    m.EntriesInImage g x := by
  have form (i j) : ∃ f ∈ weightSpace free n, m.identify (free.tau False f) = x.val i j := by
    obtain ⟨u, hu, e⟩ := m.get ((X.mem Y).mp hx i j)
    obtain ⟨f, hf, rfl⟩ := component_one free_positive hu
    exact ⟨f, hf, e⟩
  choose f hf e using form
  have pay (i j) : RegularDefect O (f i j).val :=
    m.regularDefect g (hf i j) (by rw [e]; exact b i j)
  let P := adjoinCoefficients O (fun p : Y.indices × X.indices => (f p.1 p.2).val)
  have mem (i j) : (f i j).val ∈ P :=
    mem_adjoinCoefficients O (fun p : Y.indices × X.indices => (f p.1 p.2).val) (i, j)
  have good : EquivariantCoordinates P :=
    good_adjoinCoefficients g hn (f := Function.uncurry f)
      (fun _ => hf _ _) (fun _ => pay _ _) fun a p =>
        m.conjugation_stable x f (fun i j => unit_weight free hn (hf i j)) e P.toSubmodule mem a p.1 p.2
  intro i j
  rw [← e]
  exact m.inImage_tau g (filled f hf e good i j)

/-- Matrix-grade support in the universal model. -/
lemma corner :
    SupportedIn (X.cx Y h).toGrading
      (fun i => ∃ a b, i = bidegree a b ∧ a ≤ b ∧ (a = 0 → b = 0)) := by
  intro i x hx ne
  by_contra bad
  apply ne
  refine Subtype.ext (Matrix.ext fun s t => ?_)
  obtain ⟨u, hu, e⟩ := m.get ((X.mem Y).mp hx s t)
  have : u = 0 := by
    by_contra nu
    exact bad (positive_component free_positive False hu nu)
  rw [← e, this, map_zero]
  rfl

end CobarMap

/-- Grades witnessing low cohomology (and only ones possible below δ=2). -/
def LowDegree (i : Degree) : Prop := i = 0 ∨ i = bidegree 1 1

namespace CobarMap

variable {z : Degree} {h : EquivariantComplex C ρ}
include m

lemma lowDegree {x} (hx : x ∈ (X.cx Y h).component z) (dx : (X.cx Y h).d x = 0)
    (ne : x ≠ 0) (low : totalDegree z < 2) : LowDegree z := by
  obtain ⟨a, b, rfl, ab, ha⟩ := m.corner hx ne
  rw [δ_bidegree] at low
  rcases show a = 0 ∨ a = 1 by omega with rfl | rfl
  · exact Or.inl (by rw [ha rfl, bidegree_zero])
  by_cases t : b = 1
  · exact Or.inr (by rw [t])
  exfalso; apply ne
  exact Subtype.ext (Matrix.ext fun i j =>
    m.inject_one (by omega) ((X.mem Y).mp hx i j)
      (congrArg (fun u => u.val i j) dx))

lemma closed_lowDegree (hz : LowDegree z) {x} (hx : x ∈ (X.cx Y h).component z) :
    (X.cx Y h).d x = 0 := by
  by_contra ne
  obtain ⟨a, b, e, ab, _⟩ := m.corner ((X.cx Y h).d_mem hx) ne
  rcases hz with rfl|rfl
  · change bidegree 1 0 = bidegree a b at e
    rcases bidegree_inj.mp e with ⟨rfl, rfl⟩
    omega
  · rw [bidegree_step] at e
    rcases bidegree_inj.mp e with ⟨rfl, rfl⟩
    omega

lemma entriesInImage_lowDegree (g : EquivariantCoordinates O) (hz : LowDegree z) {x}
    (hx : x ∈ (X.cx Y h).component z) :
    m.EntriesInImage g x := by
  intro i j
  obtain ⟨u, hu, e⟩ := m.get ((X.mem Y).mp hx i j)
  rw [← e]
  rcases hz with rfl|rfl
  · obtain ⟨c, rfl⟩ := component_zero free_positive (m := 0) hu
    exact ⟨c • 1, by rw [map_smul, map_one]⟩
  · obtain ⟨f, hf, rfl⟩ := component_one free_positive hu
    obtain ⟨v, rfl⟩ := equivariantCoordinates_free.linearCoordinate_surj hf
    exact m.inImage_tau g (g.linearCoordinate v).property

end CobarMap

end

end OAI.RepresentationTheory.Graded.CobarComparison

namespace OAI.RepresentationTheory.Graded.CobarComparison

noncomputable section

open CurrentAlgebra
open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex
open scoped Classical

open OAI.CategoryTheory.BigradedDG

variable {U W Z : Cochain}

structure ShiftGrading (Z : Cochain) : Prop where
  low_degree_support : ∀ ⦃i z⦄, Morita.Homogeneous i (X := Z) z → z ≠ 0 → totalDegree i < 2 → LowDegree i
  prior : ∀ ⦃i⦄, LowDegree i → ∀ ⦃x⦄, x ∈ Z.G (i-step) → x = 0

lemma ShiftGrading.reflect (h : ShiftGrading Z) {i} (hi : LowDegree i) {z} (hz : z ∈ Z.G i)
    (ez : z ∈ Z.d.range) : z = 0 := by
  obtain ⟨x, rfl⟩ := ez
  have : Z.d (Z.cx.proj (i-step) x) = Z.d x := by
    rw [← Z.d_proj]
    exact Z.cx.mem_component.mp hz
  rw [← this, h.prior hi (Z.cx.mem_component.mpr (Z.cx.proj_idempotent ..)), map_zero]

lemma ShiftGrading.injective (h : ShiftGrading Z) {i} (hi : LowDegree i) {x y}
    (hx : x ∈ Z.G i) (hy : y ∈ Z.G i)
    {dx : Z.d x = 0} {dy : Z.d y = 0} (e : Z.cl x dx = Z.cl y dy) :
    x = y :=
  sub_eq_zero.mp (h.reflect hi (Submodule.sub_mem _ hx hy) ((Z.cl_eq ..).mp e))

/-- Identify a grade of source (here, universal Ω) with cycles in target. -/
structure BijectiveAt (U Z : Cochain) (F : U → Z) (i : Degree) : Prop where
  inj : ∀ ⦃u⦄, u ∈ U.G i → F u = 0 → u = 0
  surj : ∀ ⦃z⦄, z ∈ Z.G i → Z.d z = 0 → ∃ u ∈ U.G i, F u = z

/-- Sufficient cycle-level test for `Morita.ConeBound` 2. -/
lemma ShiftGrading.gap (r : ShiftGrading Z) (a : Hom W U) (F : U → Z) (b : Hom W Z)
    (toe : ∀ i, LowDegree i → BijectiveAt U Z F i)
    (square : ∀ w, F (a w) = b w)
    (inj : Function.Injective a)
    (lift : ∀ ⦃i⦄, LowDegree i → ∀ ⦃u⦄, u ∈ U.G i → U.d u = 0 ∧ ∃ w, a w = u)
    (foot : ∀ ⦃i u⦄, u ∈ U.G i → U.d u = 0 → u ≠ 0 → totalDegree i < 2 → LowDegree i)
    (two : ∀ ⦃i⦄, totalDegree i = 2 → ∀ ⦃w⦄, w ∈ W.G i → W.d w = 0 → F (a w) ∈ Z.d.range → w ∈
        W.d.range) :
    Morita.ConeBound 2 (Morita.CohomologyMap.ofMap b) := by
  constructor
  · intro i le x hx
    obtain ⟨w, hw, dw, rfl⟩ := W.surj_G hx
    change (mapH b) _ = 0 → _
    rw [mapH_cl, Z.cl_eq0, W.cl_eq0]
    intro bx
    rcases le.eq_or_lt with e|lt
    · exact two e hw dw (by rwa [square])
    by_cases ne : a w = 0
    · rw [inj (ne.trans a.map_zero.symm)]
      exact Submodule.zero_mem _
    have hi := foot (a.preservesDegree hw) (by rw [← a.comm, dw, map_zero]) ne lt
    have := r.reflect hi (b.preservesDegree hw) bx
    exact (ne ((toe i hi).inj (a.preservesDegree hw) ((square w).trans this))).elim
  · intro i lt x hx
    by_cases z : x = 0
    · exact ⟨0, Morita.Homogeneous.zero, (map_zero _).trans z.symm⟩
    have hi := r.low_degree_support hx z lt
    obtain ⟨y, hy, dy, rfl⟩ := Z.surj_G hx
    obtain ⟨u, hu, eu⟩ := (toe i hi).surj hy dy
    obtain ⟨du, w, rfl⟩ := lift hi hu
    have hw := (chainCompatible_map a).grade.reflect inj hu
    have dw : W.d w = 0 := inj (by rw [a.commute_d, du, a.map_zero])
    refine ⟨W.cl w dw, W.cl_G dw hw, ?_⟩
    change (mapH b) _ = _
    rw [mapH_cl]
    exact Z.cl_congr ((square w).symm.trans eu)

variable {O : CoordinateRing FreeGroupOnNonzeroMatrices}
variable {B : Type} [Group B] {K : CoordinateRing B}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
  {C : Complex ℂ A} {ρ : RationalRep K A}

abbrev matrixComplex (X Y : MatrixModule K) (h : EquivariantComplex C ρ) : Cochain where
  V := X.hom Y ρ
  cx := X.cx Y h

variable {X Y : MatrixModule K} {h : EquivariantComplex C ρ} (m : CobarMap C ρ)
  (g : EquivariantCoordinates O)

structure IdentifiesImage (a : Hom W (matrixComplex X Y h)) : Prop where
  inj : Function.Injective a
  in_range : ∀ w, m.EntriesInImage g (a w)
  surj : ∀ ⦃i u⦄, u ∈ (X.cx Y h).component i → m.EntriesInImage g u → ∃ w, a w = u

def ExactnessCriterion (O : CoordinateRing FreeGroupOnNonzeroMatrices)
    (F : matrixComplex X Y h → Z) :
    Prop :=
  ∀ (n : ℕ), 1 < n → ∀ (u : matrixComplex X Y h), u ∈ (X.cx Y h).component (bidegree 1 n) →
    F ((X.cx Y h).d u) ∈ Z.d.range →
    ∀ (f : Y.indices → X.indices → free.O),
      (∀ i j, f i j ∈ weightSpace free n) →
      (∀ i j, m.identify (free.tau False (f i j)) = u.val i j) →
      EquivariantCoordinates (adjoinCoefficients O (fun p : Y.indices ×
            X.indices => (f p.1 p.2).val)) →
      ∀ i j, (f i j).val ∈ O

theorem IdentifiesImage.gap {a : Hom W (matrixComplex X Y h)}
    (ra : IdentifiesImage m g a) (r : ShiftGrading Z) (F : matrixComplex X Y h → Z) (b : Hom W Z)
    (holds : ExactnessCriterion m (Z := Z) O F)
    (toe : ∀ i, LowDegree i → BijectiveAt (matrixComplex X Y h) Z F i)
    (square : ∀ w, F (a w) = b w) :
    Morita.ConeBound 2 (Morita.CohomologyMap.ofMap b) := by
  refine r.gap a F b toe square ra.inj ?_ (fun _ _ hu => m.lowDegree (h := h) hu) ?_
  · intro i hi u hu
    exact ⟨m.closed_lowDegree (h := h) hi hu, ra.surj hu (m.entriesInImage_lowDegree
          (h := h) g hi hu)⟩
  intro i hi w hw dw exactF
  by_cases z : a w = 0
  · rw [ra.inj (z.trans a.map_zero.symm)]
    exact Submodule.zero_mem _
  obtain ⟨d, n, rfl, dn, -⟩ := m.corner (h := h) (a.preservesDegree hw) z
  rw [δ_bidegree] at hi
  have : d = 2 := by omega
  subst d
  have hn : 1 < n := by omega
  have ga : a w ∈ (X.cx Y h).component (bidegree 2 n) := a.preservesDegree hw
  have da : (matrixComplex X Y h).d (a w) = 0 := by rw [← a.commute_d,dw,a.map_zero]
  obtain ⟨v, hv, dv⟩ := m.exists_degree_one_primitive (h := h) hn ga da
  have restored : m.EntriesInImage g v :=
    m.restore (h := h) g (by omega) hv (holds n hn v hv (dv.symm ▸ exactF)) (dv.symm ▸ ra.in_range w)
  obtain ⟨y, rfl⟩ := ra.surj hv restored
  exact ⟨y, ra.inj ((a.commute_d y).trans dv)⟩

end

end OAI.RepresentationTheory.Graded.CobarComparison
