import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
Coordinate rings of functions and their behavior under products and pullbacks.
-/

/-! Regular functions with values in a vector space, on points distinguished (or not) by a
specified algebra of scalar-valued functions. -/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

abbrev CoordinateRing (X : Type) := Subalgebra ℂ (X → ℂ)

/-- A vector-valued regular function is an algebraic tensor. -/
inductive IsPolynomial (O : CoordinateRing X) : (X → V) → Prop
  | gen {s : X → ℂ} (hs : s ∈ O) (v : V) : IsPolynomial O (fun x => s x • v)
  | add {f g} (hf : IsPolynomial O f) (hg : IsPolynomial O g) : IsPolynomial O (fun x => f x + g x)

namespace IsPolynomial
variable {O : CoordinateRing X} {P : CoordinateRing Y} {f f' : X → V} {g : X → W}

theorem congr (hf : IsPolynomial O f) (h : ∀ x, f x = f' x) : IsPolynomial O f' :=
  funext h ▸ hf

theorem const (v : V) : IsPolynomial O (fun _ => v) :=
  (gen O.one_mem v).congr (by simp)

theorem sum {ι : Type} {s : Finset ι} {f : ι → X → V}
    (h : ∀ i ∈ s, IsPolynomial O (f i)) : IsPolynomial O (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (O := O) (0 : V))
  | @insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa only [Finset.sum_insert hi] using h.1.add (ih h.2)

theorem mono {O' : CoordinateRing X} (hf : IsPolynomial O f) (h : O ≤ O') : IsPolynomial O' f := by
  induction hf with
  | gen hs v => exact gen (h hs) v
  | add _ _ if' ig => exact if'.add ig

theorem map (hf : IsPolynomial O f) (l : V →ₗ[ℂ] W) : IsPolynomial O (fun x => l (f x)) := by
  induction hf with
  | gen hs v => simpa only [map_smul] using gen hs (l v)
  | add _ _ if' ig => simpa only [map_add] using if'.add ig

theorem comap (l : V →ₗ[ℂ] W) (hl : Function.Injective l)
    (h : IsPolynomial O (fun x => l (f x))) : IsPolynomial O f := by
  obtain ⟨l', hl'⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  exact (h.map l').congr fun x => LinearMap.congr_fun hl' (f x)

theorem subtype {S : Submodule ℂ V} {f : X → S}
    (h : IsPolynomial O (fun x => (f x).val)) : IsPolynomial O f :=
  comap S.subtype Subtype.val_injective h

theorem scalar {f : X → ℂ} : IsPolynomial O f ↔ f ∈ O := by
  constructor
  · intro h
    induction h with
    | @gen s hs v => exact O.mul_mem hs (O.algebraMap_mem v)
    | add _ _ ih ih' => exact O.add_mem ih ih'
  · exact fun h => (gen h (1 : ℂ)).congr (by simp)

theorem smul {s : X → ℂ} (hs : IsPolynomial O s) (hf : IsPolynomial O f) :
    IsPolynomial O (fun x => s x • f x) := by
  induction hf with
  | gen ht v =>
    exact (gen (O.mul_mem (scalar.mp hs) ht) v).congr (fun x => mul_smul ..)
  | add _ _ ih ih' => simpa only [smul_add] using ih.add ih'

theorem app (hf : IsPolynomial O f) {l : X → V →ₗ[ℂ] W}
    (hl : ∀ v, IsPolynomial O (fun x => l x v)) :
    IsPolynomial O (fun x => l x (f x)) := by
  induction hf with
  | gen hs v => simpa only [map_smul] using (scalar.mpr hs).smul (hl v)
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'

theorem bilinear (hf : IsPolynomial O f) (hg : IsPolynomial O g) (b : V →ₗ[ℂ] W →ₗ[ℂ] U) :
    IsPolynomial O (fun x => b (f x) (g x)) :=
  hg.app (fun w => hf.map (b.flip w))

theorem tmul (hf : IsPolynomial O f) (hg : IsPolynomial O g) :
    IsPolynomial O (fun x => f x ⊗ₜ[ℂ] g x) :=
  hf.bilinear hg (TensorProduct.mk ..)

theorem mul {A : Type} [Ring A] [Algebra ℂ A]
    {f g : X → A} (hf : IsPolynomial O f) (hg : IsPolynomial O g) :
    IsPolynomial O (fun x => f x * g x) :=
  hf.bilinear hg (LinearMap.mul ℂ A)

theorem pow {A : Type} [Ring A] [Algebra ℂ A] {f : X → A}
    (hf : IsPolynomial O f) (n : ℕ) : IsPolynomial O (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem neg (hf : IsPolynomial O f) : IsPolynomial O (fun x => -f x) :=
  hf.map (-LinearMap.id)

theorem sub (hf : IsPolynomial O f) (hg : IsPolynomial O f') :
    IsPolynomial O (fun x => f x - f' x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pair (hf : IsPolynomial O f) (hg : IsPolynomial O g) :
    IsPolynomial O (fun x => (f x, g x)) :=
  ((hf.map (LinearMap.inl ..)).add (hg.map (LinearMap.inr ..))).congr (by simp)

theorem pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] {f : X → ∀ i, M i}
    (h : ∀ i, IsPolynomial O (fun x => f x i)) : IsPolynomial O f := by
  let := Fintype.ofFinite ι
  refine (sum (s := Finset.univ) fun i _ => (h i).map (LinearMap.single ℂ M i)).congr ?_
  intro x
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i] <;> simp +contextual

theorem matrix {ι κ : Type} [Finite ι] [Finite κ] {f : X → Matrix ι κ V}
    (h : ∀ i j, IsPolynomial O (fun x => f x i j)) : IsPolynomial O f :=
  pi (fun i => pi (h i))

theorem linear [FiniteDimensional ℂ V] {l : X → V →ₗ[ℂ] W}
    (h : ∀ v, IsPolynomial O (fun x => l x v)) : IsPolynomial O l := by
  let e := ((finBasis ℂ V).constr (M' := W) ℂ)
  exact comap e.symm.toLinearMap e.symm.injective (pi fun i => h _)

end IsPolynomial

/-- The submodule of polynomial functions with values in V. -/
def polySub (O : CoordinateRing X) (V : Type) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (X → V) where
  carrier := Set.ofPred (IsPolynomial O)
  add_mem' := IsPolynomial.add
  zero_mem' := IsPolynomial.const 0
  smul_mem' c _ := (IsPolynomial.const c).smul

@[simp] theorem mem_polySub {O : CoordinateRing X} {f : X → V} :
    f ∈ polySub O V ↔ IsPolynomial O f := .rfl

/-- Regularity for a map of spaces with coordinates. -/
def IsRegular (O : CoordinateRing X) (P : CoordinateRing Y) (u : X → Y) : Prop :=
  ∀ ⦃s : Y → ℂ⦄, s ∈ P → (fun x => s (u x)) ∈ O

variable {O : CoordinateRing X} {P : CoordinateRing Y} {u : X → Y} {Z : Type} {Q : CoordinateRing Z}

theorem IsPolynomial.comp {f : Y → V} (hf : IsPolynomial P f) (hu : IsRegular O P u) :
    IsPolynomial O (fun x => f (u x)) := by
  induction hf with
  | gen hs v => exact gen (hu hs) v
  | add _ _ ih ih' => exact ih.add ih'

namespace IsRegular

theorem id : IsRegular O O (fun x => x) := fun _ h => h

theorem comp {v : Y → Z} (hv : IsRegular P Q v) (hu : IsRegular O P u) :
    IsRegular O Q (fun x => v (u x)) :=
  fun _ h => hu (hv h)

theorem const (y : Y) : IsRegular O P (fun _ => y) :=
  fun _ _ => IsPolynomial.scalar.mp (IsPolynomial.const _)

def pre (u : X → Y) : (Y → ℂ) →ₐ[ℂ] (X → ℂ) :=
  AlgHom.pi (fun x => Pi.evalAlgHom ℂ _ (u x))

theorem adjoin {S : Set (Y → ℂ)}
    (h : ∀ s ∈ S, (fun x => s (u x)) ∈ O) : IsRegular O (Algebra.adjoin ℂ S) u := by
  change Algebra.adjoin ℂ S ≤ O.comap (pre u)
  exact Algebra.adjoin_le (fun s hs => h s hs)

end IsRegular

def CoordinateRing.prod (O : CoordinateRing X) (P : CoordinateRing Y) : CoordinateRing (X × Y) :=
  Algebra.adjoin ℂ ({t | ∃ s ∈ O, t = fun p => s p.1} ∪ {t | ∃ s ∈ P, t = fun p => s p.2})

theorem IsRegular.fst : IsRegular (O.prod P) O Prod.fst :=
  fun s hs => Algebra.subset_adjoin (Or.inl ⟨s, hs, rfl⟩)

theorem IsRegular.snd : IsRegular (O.prod P) P Prod.snd :=
  fun s hs => Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)

theorem IsRegular.pair {v : X → Z} (hu : IsRegular O P u) (hv : IsRegular O Q v) :
    IsRegular O (P.prod Q) (fun x => (u x, v x)) := by
  apply IsRegular.adjoin
  rintro _ (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
  · exact hu hs
  · exact hv hs

theorem CoordinateRing.curry {s : X × Y → ℂ} (hs : s ∈ O.prod P) :
    IsPolynomial O (fun x y => s (x, y)) := by
  induction hs using Algebra.adjoin_induction with
  | mem s hs =>
    rcases hs with (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact ((IsPolynomial.gen ht (1 : Y → ℂ))).congr (fun x => by ext y; simp)
    · exact IsPolynomial.const t
  | algebraMap z => exact IsPolynomial.const (fun _ => z)
  | add _ _ _ _ ih ih' => exact ih.add ih'
  | mul _ _ _ _ ih ih' => exact ih.mul ih'

theorem IsPolynomial.curry {f : X × Y → V} (h : IsPolynomial (O.prod P) f) :
    IsPolynomial O (fun x y => f (x, y)) := by
  induction h with
  | gen hs v =>
    let l : (Y → ℂ) →ₗ[ℂ] (Y → V) :=
      LinearMap.pi (fun y => (LinearMap.proj y).smulRight v)
    exact (CoordinateRing.curry hs).map l
  | add _ _ ih ih' => exact ih.add ih'

theorem IsPolynomial.uncurry {f : X → Y → V} (h : IsPolynomial O f)
    (h' : ∀ x, IsPolynomial P (f x)) :
    IsPolynomial (O.prod P) (fun p => f p.1 p.2) := by
  let g : X → polySub P V := fun x => ⟨_, h' x⟩
  have hg : IsPolynomial O g := IsPolynomial.subtype h
  let evalL : Y → polySub P V →ₗ[ℂ] V :=
    fun y => LinearMap.proj y ∘ₗ (polySub P V).subtype
  exact (hg.comp (IsRegular.fst (P := P))).app (l := fun p => evalL p.2)
    (fun s => (mem_polySub.mp s.property).comp IsRegular.snd)

/-- Polynomiality is detected on all linear functionals provided the function already has finite
rank. -/
theorem IsPolynomial.of_dual {f : X → V} (hf : IsPolynomial ⊤ f)
    (h : ∀ l : Dual ℂ V, (fun x => l (f x)) ∈ O) : IsPolynomial O f := by
  let b := Basis.ofVectorSpace ℂ V
  have aux : ∃ S : Finset _, ∀ x, (b.repr (f x)).support ⊆ S := by
    clear h
    induction hf with
    | gen hs v =>
      exact ⟨(b.repr v).support, fun x => by rw [map_smul]; exact Finsupp.support_smul⟩
    | add _ _ ih ih' =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨T, hT⟩ := ih'
      refine ⟨S ∪ T, fun x => ?_⟩
      rw [map_add]
      exact (Finsupp.support_add.trans (Finset.union_subset_union (hS x) (hT x)))
  obtain ⟨S, hS⟩ := aux
  refine (IsPolynomial.sum (s := S) fun i _ => IsPolynomial.gen (h (b.coord i)) (b i)).congr
    fun x => ?_
  refine Eq.trans ?_ (b.linearCombination_repr _)
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact (Finset.sum_subset (hS x) (by simp +contextual)).symm

theorem dual_ext {x y : V} (h : ∀ l : Dual ℂ V, l x = l y) : x = y := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, h, sub_self]

theorem dual_span {A : Type} {f : A → V}
    (h : ∀ l : Dual ℂ V, (∀ a, l (f a) = 0) → ∀ v, l v = 0) :
    Submodule.span ℂ (Set.range f) = ⊤ := by
  let S := Submodule.span ℂ (Set.range f)
  suffices ∀ v, S.mkQ v = 0 from
    top_unique (fun v _ => (Submodule.Quotient.mk_eq_zero S).mp (this v))
  intro v
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  exact h (l ∘ₗ S.mkQ) (fun a => by
    have h0 : S.mkQ (f a) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.comp_apply, h0, map_zero]) v

private theorem retractExists :
    ∃ p : Dual ℂ (Dual ℂ V) →ₗ[ℂ] V, p ∘ₗ Dual.eval ℂ V = LinearMap.id :=
  (Dual.eval ℂ V).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    fun _ _ h => dual_ext fun l => LinearMap.congr_fun h l)

/-- Extend a functional on scalars to functions on V, naturally on finite-rank functions. -/
def integrate (μ : Dual ℂ (X → ℂ)) : (X → V) →ₗ[ℂ] V :=
  let i : Dual ℂ V →ₗ[ℂ] Dual ℂ (X → V) := {
    toFun l := μ ∘ₗ LinearMap.pi (fun x => l ∘ₗ LinearMap.proj x)
    map_add' := by
      intro l m
      ext f
      exact μ.map_add (fun x => l (f x)) _
    map_smul' := by
      intro c l
      ext f
      exact μ.map_smul c (fun x => l (f x)) }
  retractExists.choose ∘ₗ i.flip

theorem integrate_gen (μ : Dual ℂ (X → ℂ)) (s : X → ℂ) (v : V) :
    integrate μ (fun x => s x • v) = μ s • v := by
  refine Eq.trans ?_ (LinearMap.congr_fun retractExists.choose_spec (μ s • v))
  apply congrArg retractExists.choose
  ext l
  change μ (fun x => l (s x • v)) = l (μ s • v)
  have : (fun x => l (s x • v)) = l v • s := by ext; simp [mul_comm]
  rw [this, map_smul, map_smul]
  exact mul_comm ..

theorem integrate_map {f : X → V} (μ : Dual ℂ (X → ℂ)) (hf : IsPolynomial O f) (l : V →ₗ[ℂ] W) :
    integrate μ (fun x => l (f x)) = l (integrate μ f) := by
  induction hf with
  | gen hs v => simp only [map_smul, integrate_gen]
  | @add f g _ _ ih ih' =>
    have : (fun x => l (f x + g x)) = (fun x => l (f x)) + (fun x => l (g x)) :=
      funext fun _ => map_add ..
    rw [this, map_add, ih, ih']
    rw [← map_add, ← map_add]
    rfl

@[simp] theorem integrate_scalar (μ : Dual ℂ (X → ℂ)) (f : X → ℂ) :
    integrate μ f = μ f := by
  simpa using integrate_gen μ f (1 : ℂ)

theorem integrate_dual {f : X → V} (μ : Dual ℂ (X → ℂ)) (hf : IsPolynomial O f) (l : Dual ℂ V) :
    l (integrate μ f) = μ (fun x => l (f x)) := by
  rw [← integrate_map μ hf, integrate_scalar]

theorem map_sum_fun (l : (X → V) →ₗ[ℂ] W) {ι : Type} (s : Finset ι)
    (f : ι → X → V) :
    l (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, l (f i) := by
  rw [← map_sum]
  simp [← Finset.sum_apply]

theorem map_add_fun (l : (X → V) →ₗ[ℂ] W) (f g : X → V) :
    l (fun x => f x + g x) = l f + l g :=
  l.map_add f g

theorem map_smul_fun (l : (X → V) →ₗ[ℂ] W) (c : ℂ) (f : X → V) :
    l (fun x => c • f x) = c • l f :=
  l.map_smul c f

theorem map_mul_fun (l : (X → ℂ) →ₗ[ℂ] W) (c : ℂ) (f : X → ℂ) :
    l (fun x => c * f x) = c • l f :=
  l.map_smul c f

end

end OAI.RepresentationTheory.Algebraic
