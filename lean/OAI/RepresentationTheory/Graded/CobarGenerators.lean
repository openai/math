import OAI.RepresentationTheory.EquivariantMatrices
import OAI.RepresentationTheory.Graded.BalancedContraction
import OAI.RepresentationTheory.Graded.CofreeComparison

/-!
Splitting off a final generator gives a tensor-generation criterion for the equivariant cobar
category.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Algebraic
open scoped TensorProduct
open MatrixKernel CurrentAlgebra

universe v u

variable {I G N : Type} [Group G] [Group N]
variable {O : CoordinateRing G} {R : DilationGroup N} {X : I → MatrixModule O} {i j k : I}
variable {K : ReductiveAction R O}

namespace FreeExtension

abbrev SupportCone (i : Degree) := ∃ a b, i = bidegree a b ∧ a ≤ b ∧ (a = 0 → b = 0)

abbrev Supported (Y : Cochain) := SupportedIn Y.cx.toGrading SupportCone

abbrev across (A : Morita.IndexedCategory I) {k j i : I} :=
  (A.compPair i j k).e

scoped infixr:70 " ⋈ " => across _

end FreeExtension

open FreeExtension

namespace ReductiveAction
variable (K)

/-- Matrix category of Ω. -/
abbrev cobarCategory (X : I → MatrixModule O) := (K.equivariantDGA False).homCategory X

abbrev cobarHom (X : I → MatrixModule O) := (K.cobarCategory X).homComplex

abbrev cobarHomScalar (X : I → MatrixModule O) : ScalarIntertwiner X i j →ₗ[ℂ] K.cobarHom X i j :=
  (X i).includeScalar (X j) (K.equivariantDGA False)

lemma mat_entry {x : K.cobarHom X i j} {d}
    (hx : x ∈ (K.cobarHom X i j).G d) (u v) :
    x.1 u v ∈ (R.form False).component d :=
  (MatrixModule.mem (h := (K.equivariantDGA False).equivariantComplex) _ _).mp hx u v

lemma mat_within : Supported (K.cobarHom X i j) := by
  intro d x hx n
  by_contra h
  apply n
  exact Subtype.ext (Matrix.ext fun i j =>
    by_contra fun e => h (positive_component K.positive False
      (K.mat_entry hx i j) e))

lemma mat_zero {x : K.cobarHom X i j} (hx : x ∈ (K.cobarHom X i j).G 0) :
    ∃ z, K.cobarHomScalar X z = x :=
  ⟨_, (X i).includeScalar_clear (X j) (K.gradedAugmentation False) hx⟩

end ReductiveAction

namespace FreeExtension

abbrev cobarForms (R : DilationGroup N) := R.Form False

abbrev tensorAction (K : ReductiveAction R O) := (K.forms False).tensor (K.forms False)

private lemma pulling (R : DilationGroup N) :
    ∃ l : cobarForms R →ₗ[ℂ] (cobarForms R ⊗[ℂ] cobarForms R), l 1 = 0 ∧
      ∀ x f, l (x * R.tau False f) = x ⊗ₜ[ℂ] R.tau False f := by
  let a : cobarForms R →ₐ[ℂ] (cobarForms R ⊗[ℂ] cobarForms R) := Algebra.TensorProduct.includeLeft
  let b : cobarForms R →ₐ[ℂ] (cobarForms R ⊗[ℂ] cobarForms R) :=
    (Algebra.ofId _ _).comp (R.aug False)
  obtain ⟨l, h, e⟩ := (R.freeFormAlgebra False).deriv a b
    ((TensorProduct.mk ℂ _ _ 1) ∘ₗ R.letter False) False.elim
  refine ⟨l, by simpa using (e 1 1).symm, fun x f => ?_⟩
  have v : l (R.tau False f) = 1 ⊗ₜ[ℂ] R.tau False f := h _
  rw [e, v, show b (R.tau False f) = 0 by simp [b], mul_zero, zero_add]
  simp [a, Algebra.TensorProduct.tmul_mul_tmul]

def splitLastGenerator (R : DilationGroup N) := (pulling R).choose

lemma pullGenerator_last (x : cobarForms R) (f : R.O) :
    splitLastGenerator R (x * R.tau False f) = x ⊗ₜ[ℂ] R.tau False f :=
  (pulling R).choose_spec.2 _ _

lemma pullGenerator_one : splitLastGenerator R 1 = 0 := (pulling R).choose_spec.1

lemma pullGenerator_step (h : R.Positive) {x : cobarForms R} {m : ℕ}
    (hx : x ∈ (R.form False).component (bidegree 1 m)) (a : cobarForms R) :
    splitLastGenerator R (a * x) = a ⊗ₜ[ℂ] x := by
  obtain ⟨_, _, rfl⟩ := component_one h hx
  exact pullGenerator_last ..

lemma pullGenerator_maps (K : ReductiveAction R O) :
    (K.forms False).Intertwines (tensorAction K) (splitLastGenerator R) := by
  intro g x
  induction x using (R.tau_gen False).word with
  | scalar c =>
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [map_smul, pullGenerator_one, (K.equivariantDGA False).acts.one, map_zero]
  | add _ _ h k => simp only [map_add,h,k]
  | next a _ f =>
    rw [(K.equivariantDGA False).acts.mul, K.forms_tau, pullGenerator_last, pullGenerator_last,
        ← K.forms_tau]
    rfl

open Filter

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (L : Grading ℂ V)

lemma exists_eventual_linearMap {T : Type*} (l : Filter T) [l.NeBot] (f : T → V →ₗ[ℂ] W)
    (h : ∀ d, ∀ x ∈ L.component d, ∃ y, ∀ᶠ t in l, f t x = y) :
    ∃ F : V →ₗ[ℂ] W, ∀ x, ∀ᶠ t in l, f t x = F x := by
  have h' (x) : ∃ y, ∀ᶠ t in l, f t x = y :=
    L.induction x h fun _ _ ⟨u, a⟩ ⟨v, b⟩ =>
      ⟨u+v, (a.and b).mono fun _ ⟨i, j⟩ => by rw [map_add, i, j]⟩
  choose g e using h'
  refine ⟨⟨⟨g, ?_⟩, ?_⟩, e⟩
  · intro x y; obtain ⟨_, a, b, c⟩ := ((e (x+y)).and ((e x).and (e y))).exists
    rw [← a, map_add, b, c]
  · intro c x; obtain ⟨_, a, b⟩ := ((e (c • x)).and (e x)).exists
    change g _ = c • g x
    rw [← a, map_smul, b]

lemma vary (f : Degree → V →ₗ[ℂ] W) :
    ∃ F : V →ₗ[ℂ] W, ∀ d, ∀ x ∈ L.component d, F x = f d x := by
  let g (s : Finset Degree) := ∑ i ∈ s, f i ∘ₗ L.proj i
  have e (d) (x) (hx : x ∈ L.component d) : ∀ᶠ s in atTop, g s x = f d x := by
    filter_upwards [eventually_ge_atTop ({d} : Finset Degree)] with s hs
    unfold g
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem d (hs (Finset.mem_singleton_self d))]
    · rw [LinearMap.comp_apply, L.mem_component.mp hx]
    · intro i _ n; rw [LinearMap.comp_apply, L.proj_eq_zero_of_ne n hx, map_zero]
  obtain ⟨F, h⟩ := exists_eventual_linearMap L atTop g fun d x m => ⟨_, e d x m⟩
  exact ⟨F, fun d x m =>
    let ⟨_, a, b⟩ := ((h x).and (e d x m)).exists
    a.symm.trans b⟩

end

abbrev tensorHom (K : ReductiveAction R O) (X : I → MatrixModule O) (i j : I) : Type :=
  (X i).hom (X j) (tensorAction K)

def splitLastMap : K.cobarHom X i j →ₗ[ℂ] tensorHom K X i j :=
  (X i).coeff (X j) (pullGenerator_maps K)

def fuse : K.cobarHom X j k →ₗ[ℂ] K.cobarHom X i j →ₗ[ℂ] tensorHom K X i k :=
  MatrixModule.comp _ _ _ (b := TensorProduct.mk ℂ _ _) (fun _ _ _ => rfl)

lemma fuse_letter (x : K.cobarHom X j k) {m : ℕ} {y : K.cobarHom X i j}
    (hy : y ∈ (K.cobarHom X i j).G (bidegree 1 m)) :
    splitLastMap (x ⋈ y) = fuse x y := by
  refine Subtype.ext (Matrix.ext fun a c => ?_)
  change splitLastGenerator R (∑ b, x.1 a b * y.1 b c) = ∑ b, x.1 a b ⊗ₜ[ℂ] y.1 b c
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ =>
    pullGenerator_step K.positive (K.mat_entry hy b c) _

/-- Balanced matrix factorization package. -/
structure TensorGeneration (K : ReductiveAction R O) (X : I → MatrixModule O) : Prop where
  bound {i k : I} (P : tensorHom K X i k → Prop) (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y))
    (m : ∀ j (x : K.cobarHom X j k) (y : K.cobarHom X i j), P (fuse x y)) :
    ∀ t, P t
  read {i k : I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (b : ∀ j, K.cobarHom X j k →ₗ[ℂ] K.cobarHom X i j →ₗ[ℂ] V)
    (slide : ∀ {j j'} x (s : ScalarIntertwiner X j j') y,
      b j (x ⋈ K.cobarHomScalar X s) y = b j' x (K.cobarHomScalar X s ⋈ y)) :
    ∃ l : tensorHom K X i k →ₗ[ℂ] V, ∀ j x y, l (fuse x y) = b j x y

abbrev SplitsLastDegree (d i j : Degree) := totalDegree j = 1 ∧ i + j = d

private lemma exists_graded_product (h : R.Positive) (d m : ℕ) :
    ∃ l : (cobarForms R ⊗[ℂ] cobarForms R) →ₗ[ℂ] cobarForms R,
      (∀ x ∈ (R.form False).component (bidegree (d+1) m), l (splitLastGenerator R x) = x) ∧
      ∀ i j, ∀ x ∈ (R.form False).component i, ∀ y ∈ (R.form False).component j,
        (SplitsLastDegree (bidegree (d+1) m) i j → l (x ⊗ₜ[ℂ] y) = x * y) ∧
        (¬ SplitsLastDegree (bidegree (d+1) m) i j → l (x ⊗ₜ[ℂ] y) = 0) := by
  obtain ⟨π, hπ⟩ := vary (R.form False).toGrading
    (fun i => if totalDegree i = 1 then LinearMap.id else 0)
  let D := bidegree (d+1) m
  let l := (R.form False).proj D ∘ₗ
    TensorProduct.lift ((LinearMap.mul ℂ (cobarForms R)).compl₂ π)
  refine ⟨l, ?_, ?_⟩
  · intro x hx
    refine component_induction h hx (P := fun x => l (splitLastGenerator R x) = x) (by simp)
      (fun _ _ i j => by rw [map_add, map_add, i, j]) ?_
    intro a b _ e y hy _ f hf
    rw [pullGenerator_last]
    change (R.form False).proj D (y * π (R.tau False f)) = _
    rw [hπ _ _ (component_tau False hf), ite_eq_left (by rw [δ_bidegree]; rfl), LinearMap.id_apply]
    exact (R.form False).mem_component.mp (show _ ∈ (R.form False).component (bidegree (d+1) m) from
      e ▸ component_mul hy (component_tau False hf))
  · intro i j x hx y hy
    rw [show l (x ⊗ₜ[ℂ] y) = (R.form False).proj D (x * π y) from rfl, hπ j y hy]
    constructor
    · rintro ⟨t, e⟩
      rw [ite_eq_left t, LinearMap.id_apply]
      exact (R.form False).mem_component.mp ((show i+j = D from e) ▸ (R.form False).mul_mem hx hy)
    · intro n
      split
      next t =>
        exact (R.form False).proj_eq_zero_of_ne (fun e => n ⟨t, e.symm⟩)
          ((R.form False).mul_mem hx hy)
      · rw [LinearMap.zero_apply, mul_zero, map_zero]

lemma TensorGeneration.splitLast (S : TensorGeneration K X) {d m : ℕ}
    {x : K.cobarHom X i k} (hx : x ∈ (K.cobarHom X i k).G (bidegree (d+1) m))
    {P : K.cobarHom X i k → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (next : ∀ a b, 0 < b → a + b = m →
      ∀ j, ∀ y ∈ (K.cobarHom X j k).G (bidegree d a), y ≠ 0 →
        ∀ z ∈ (K.cobarHom X i j).G (bidegree 1 b), z ≠ 0 →
          P (y ⋈ z)) :
    P x := by
  obtain ⟨l, r, g⟩ := exists_graded_product K.positive d m
  let map := (Entry.map l) ∘ₗ ((X i).hom (X k) (tensorAction K)).subtype
  let Q (t : tensorHom K X i k) := ∃ y, P y ∧ map t = y.1
  suffices b : Q (splitLastMap x) by
    obtain ⟨y, p, e⟩ := b
    rwa [show x = y from Subtype.ext
      ((Matrix.ext fun _ _ => r _ (K.mat_entry hx _ _)).symm.trans e)]
  have a (u v) : Q u → Q v → Q (u+v) := by
    rintro ⟨x, p, e⟩ ⟨y, q, h⟩
    exact ⟨_, add _ _ p q, by rw [map_add, e, h]; rfl⟩
  have z : Q 0 := ⟨_, zero, map_zero _⟩
  refine S.bound Q z a ?_ _
  intro j y w
  induction y using (K.cobarHom X j k).cx.induction
  case A _ _ h g => rw [map_add,LinearMap.add_apply]; exact a _ _ h g
  case H u y hy =>
    by_cases yz : y = 0
    · rwa [yz, map_zero, LinearMap.zero_apply]
    induction w using (K.cobarHom X i j).cx.induction
    case A _ _ h g => rw [map_add]; exact a _ _ h g
    case H v w hw =>
      by_cases wz : w = 0
      · rwa [wz, map_zero]
      have eq (i j) : map (fuse y w) i j =
          ∑ b, l (y.1 i b ⊗ₜ[ℂ] w.1 b j) :=
        map_sum l (fun b => y.1 i b ⊗ₜ[ℂ] w.1 b j) _
      by_cases p : SplitsLastDegree (bidegree (d+1) m) u v
      · have t : map (fuse y w) = (y ⋈ w).1 := by
          apply Matrix.ext; intro i j
          rw [eq]
          exact Finset.sum_congr rfl fun b _ =>
            (g _ _ _ (K.mat_entry hy i b) _ (K.mat_entry hw b j)).1 p
        obtain ⟨_, _, rfl, _⟩ := K.mat_within hy yz
        obtain ⟨_, _, rfl, b, _⟩ := K.mat_within hw wz
        obtain ⟨e, h⟩ := p
        rw [δ_bidegree, Nat.cast_eq_one] at e
        cases e
        rw [bidegree_add, bidegree_inj, add_left_inj] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨_, next _ _ b h j y hy yz w hw wz, t⟩
      · refine ⟨_, zero, Matrix.ext fun i j => ?_⟩
        rw [eq]
        exact Finset.sum_eq_zero fun b _ =>
          (g _ _ _ (K.mat_entry hy i b) _ (K.mat_entry hw b j)).2 p

end FreeExtension

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Algebraic
open scoped TensorProduct
open MatrixKernel CurrentAlgebra

universe v u

variable {I G N : Type} [Group G] [Group N]
variable {O : CoordinateRing G} {R : DilationGroup N} {X : I → MatrixModule O} {i j k : I}
variable {K : ReductiveAction R O}

namespace ReductiveAction
open FreeExtension
variable (K)

lemma lh_cobarHom (x : ScalarIntertwiner X j k) (y : K.cobarHom X i j) :
    composeLeft x y = K.cobarHomScalar X x ⋈ y :=
  Subtype.ext (Entry.left_matrix x.val y.1)

lemma rh_cobarHom (x : ScalarIntertwiner X i j) (y : K.cobarHom X j k) :
    composeRight x y = y ⋈ K.cobarHomScalar X x :=
  Subtype.ext (Entry.right_matrix x.val y.1)

theorem tensorGeneration (h : SpansCoordinates X) : TensorGeneration K X where
  bound P z a m t :=
    (h.spannedByComposites K.reductive _ _ _ _).induction t (p := P) z a m
  read b slide := by
    have h : Balanced X b := by
      intro _ _ f x y
      rw [K.lh_cobarHom, K.rh_cobarHom]
      exact slide x f y
    exact h.lifts K.reductive

theorem mat_peel (h : SpansCoordinates X) {d m : ℕ}
    {x : K.cobarHom X i k} (hx : x ∈ (K.cobarHom X i k).G (bidegree (d+1) m))
    {P : K.cobarHom X i k → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (next : ∀ a b, 0 < b → a + b = m →
      ∀ j, ∀ y ∈ (K.cobarHom X j k).G (bidegree d a), y ≠ 0 →
        ∀ z ∈ (K.cobarHom X i j).G (bidegree 1 b), z ≠ 0 →
          P (y ⋈ z)) :
    P x :=
  (K.tensorGeneration h).splitLast hx zero add next

end ReductiveAction

end

end OAI.RepresentationTheory.Graded
