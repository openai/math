import OAI.RepresentationTheory.Algebraic.RationalRep

/-!
The decomposition into matrix coefficients gives invariant averages and detects multiplicities of
irreducible representations.
-/

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable {G K : Type} [Group G] {O : CoordinateRing G} {I : K → Type} [∀ k, Fintype (I k)]

/-- Index set for a coefficient basis. -/
abbrev Indices (I : K → Type) := Σ k : K, I k × I k

def coeffs (A : ∀ k, MatrixRep O (I k)) (s : Indices I) (g : G) : ℂ :=
  (A s.1).m g s.2.1 s.2.2

/-- Data of a basis by matrix coefficients. -/
structure PeterWeylBasis (O : CoordinateRing G) (I : K → Type) [∀ k, Fintype (I k)] where
  reps : ∀ k, MatrixRep O (I k)
  independent : LinearIndependent ℂ (coeffs reps)
  spans : O.toSubmodule ≤ Submodule.span ℂ (Set.range (coeffs reps))

namespace PeterWeylBasis

variable (B : PeterWeylBasis O I) (ρ : RationalRep O V)

abbrev coeff : Indices I → G → ℂ := coeffs B.reps

theorem regular (s : Indices I) : B.coeff s ∈ O :=
  (B.reps s.1).regular _ _

/-- Simple representation (simple provided `I k` nonempty). -/
abbrev simple (k : K) : RationalRep O (I k → ℂ) := (B.reps k).rep

/-- Multiplicity space of simple k in ρ. -/
abbrev multiplicity (k : K) : Submodule ℂ ((I k → ℂ) →ₗ[ℂ] V) :=
  (B.simple k).hom ρ

theorem span_eq : Submodule.span ℂ (Set.range B.coeff) = O.toSubmodule :=
  le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact B.regular s)) B.spans

def basis : Basis (Indices I) ℂ O.toSubmodule :=
  (Basis.span B.independent).map (LinearEquiv.ofEq _ _ B.span_eq)

theorem basis_apply (s : Indices I) : (B.basis s).val = B.coeff s := by
  rw [basis, Basis.map_apply, Basis.span_apply]
  rfl

/-- Fourier coefficient functional (extended off O). -/
def moment (s : Indices I) : Dual ℂ (G → ℂ) :=
  (B.basis.coord s).exists_extend.choose

theorem moment_eq_repr (s : Indices I) (f : O.toSubmodule) :
    B.moment s f.val = B.basis.repr f s :=
  LinearMap.congr_fun (B.basis.coord s).exists_extend.choose_spec f

theorem moment_ext {f f' : G → ℂ} (hf : f ∈ O) (hf' : f' ∈ O)
    (h : ∀ s, B.moment s f = B.moment s f') : f = f' := by
  have e : (⟨f, hf⟩ : O.toSubmodule) = ⟨f', hf'⟩ := by
    apply B.basis.ext_elem
    intro s
    rw [← B.moment_eq_repr, ← B.moment_eq_repr]
    exact h s
  exact congrArg Subtype.val e

@[simp] theorem moment_coeff (s t : Indices I) [Decidable (t = s)] :
    B.moment s (B.coeff t) = if t = s then 1 else 0 := by
  rw [← basis_apply, moment_eq_repr, Basis.repr_self_apply]

theorem moment_entry (s : Indices I) (k : K) (a b : I k) [Decidable ((⟨k, a, b⟩ : Indices I) = s)] :
    B.moment s (fun g => (B.reps k).m g a b) = if ⟨k, a, b⟩ = s then 1 else 0 :=
  B.moment_coeff s ⟨k, a, b⟩

theorem moment_left {f : G → ℂ} (hf : f ∈ O) (g : G) (k : K) (i j : I k) :
    B.moment ⟨k, i, j⟩ (fun h => f (g*h)) =
      ∑ l : I k, (B.reps k).m g l i * B.moment ⟨k, l, j⟩ f := by
  have h := B.spans hf
  clear hf
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨p, a, b⟩, rfl⟩ := hm
    simp only [coeffs, MatrixRep.mul, Matrix.mul_apply, map_sum_fun, map_mul_fun, smul_eq_mul,
      moment_entry]
    by_cases e : p = k
    · subst p
      by_cases eb : b = j
      · subst b; simp
      · simp [eb]
    · simp [e]
  | zero =>
    change B.moment _ 0 = _
    simp
  | add f f' _ _ ih ih' =>
    simp only [Pi.add_apply, map_add_fun, map_add, mul_add, Finset.sum_add_distrib, ih, ih']
  | smul c f _ ih =>
    simp only [Pi.smul_apply, map_smul_fun, map_smul, ih, mul_smul_comm, Finset.smul_sum]

/-- Action of a matrix unit on the representation. -/
def block (k : K) (i j : I k) : V →ₗ[ℂ] V :=
  ρ.project (B.moment ⟨k, i, j⟩)

theorem act_block (k : K) (i j : I k) (g : G) (v : V) :
    ρ g (B.block ρ k i j v) =
      ∑ l, (B.reps k).m g l i • B.block ρ k l j v := by
  apply dual_ext
  intro d
  have hf := IsPolynomial.scalar.mp ((ρ.poly v).map d)
  simp only [block, map_sum, map_smul, ρ.project_dual, smul_eq_mul]
  rw [← B.moment_left hf]
  simpa only [LinearMap.comp_apply, ρ.mul] using
    ρ.project_dual (B.moment ⟨k, i, j⟩) v (d ∘ₗ ρ g)

def includeBlock (k : K) (j : I k) : B.multiplicity ρ k →ₗ[ℂ] V :=
  LinearMap.applyₗ (MatrixRep.std j) ∘ₗ (B.multiplicity ρ k).subtype

theorem includeBlock_apply (k : K) (j : I k) (x : B.multiplicity ρ k) :
    B.includeBlock ρ k j x = x.val (MatrixRep.std j) := rfl

theorem act_includeBlock (k : K) (j : I k) (g : G) (x : B.multiplicity ρ k) :
    ρ g (B.includeBlock ρ k j x) =
      ∑ i, (B.reps k).m g i j • B.includeBlock ρ k i x :=
  ((B.reps k).maps_iff ρ _).mp x.property g j

theorem ext_multiplicity (k : K) {x y : B.multiplicity ρ k}
    (h : ∀ j, B.includeBlock ρ k j x = B.includeBlock ρ k j y) : x = y :=
  Subtype.ext ((Pi.basisFun ℂ (I k)).ext h)

private def projectBlockFn (k : K) (j : I k) (v : V) : B.multiplicity ρ k :=
  ⟨(Pi.basisFun ℂ (I k)).constr ℂ (fun i => B.block ρ k i j v),
    ((B.reps k).maps_iff ρ _).mpr (fun g i => by
      simp only [MatrixRep.std, Basis.constr_basis, act_block])⟩

private theorem includeBlock_projectBlockFn (k : K) (i j : I k) (v : V) :
    B.includeBlock ρ k i (projectBlockFn B ρ k j v) = B.block ρ k i j v := by
  simp only [includeBlock_apply, projectBlockFn, MatrixRep.std, Basis.constr_basis]

def projectBlock (k : K) (j : I k) : V →ₗ[ℂ] B.multiplicity ρ k where
  toFun := projectBlockFn B ρ k j
  map_add' x y := B.ext_multiplicity ρ k (by simp [includeBlock_projectBlockFn])
  map_smul' c x := B.ext_multiplicity ρ k (by simp [includeBlock_projectBlockFn])

theorem includeBlock_projectBlock (k : K) (i j : I k) (v : V) :
    B.includeBlock ρ k i (B.projectBlock ρ k j v) = B.block ρ k i j v :=
  includeBlock_projectBlockFn B ρ k i j v

theorem block_includeBlock_formula (k p : K) (i j : I k) (a : I p) (x : B.multiplicity ρ p) :
    B.block ρ k i j (B.includeBlock ρ p a x) =
      ∑ b, B.moment ⟨k, i, j⟩ (B.coeff ⟨p, b, a⟩) • B.includeBlock ρ p b x := by
  change integrate _ (fun g => ρ g (B.includeBlock ρ p a x)) = _
  simp only [act_includeBlock, map_sum_fun, integrate_gen]
  rfl

@[simp] theorem projectBlock_includeBlock (k : K) (j : I k) (x : B.multiplicity ρ k) :
    B.projectBlock ρ k j (B.includeBlock ρ k j x) = x := by
  apply B.ext_multiplicity ρ k
  intro i
  rw [includeBlock_projectBlock, block_includeBlock_formula]
  simp

theorem projectBlock_includeBlock_ne {k p : K} {j : I k} {a : I p}
    (h : (⟨k, j⟩ : Σ k, I k) ≠ ⟨p, a⟩) (x : B.multiplicity ρ p) :
    B.projectBlock ρ k j (B.includeBlock ρ p a x) = 0 := by
  apply B.ext_multiplicity ρ k
  intro i
  rw [includeBlock_projectBlock, block_includeBlock_formula, map_zero]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [moment_coeff, ite_eq_right, zero_smul]
  exact fun he => h (congrArg (fun s : Indices I => (⟨s.1, s.2.2⟩ : Σ k, I k)) he.symm)

theorem induction (v : V) {P : V → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (give : ∀ k j x, P (B.includeBlock ρ k j x)) : P v := by
  let T := Σ k : K, I k × B.multiplicity ρ k
  let f : T → V := fun t => B.includeBlock ρ t.1 t.2.1 t.2.2
  have span : Submodule.span ℂ (Set.range f) = ⊤ := by
    apply dual_span
    intro l h w
    have hh : (fun g => l (ρ g w)) = 0 := by
      apply B.moment_ext (IsPolynomial.scalar.mp ((ρ.poly w).map l)) O.zero_mem
      rintro ⟨k, i, j⟩
      rw [map_zero, ← ρ.project_dual]
      change l (B.block ρ k i j w) = 0
      rw [← B.includeBlock_projectBlock]
      exact h ⟨k, i, _⟩
    simpa using congrFun hh 1
  have hv : v ∈ Submodule.span ℂ (Set.range f) := by rw [span]; trivial
  suffices ∀ z : ℂ, P (z • v) from by simpa using this 1
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨k, i, x⟩, rfl⟩ := h
    intro z
    simpa only [map_smul] using give k i (z • x)
  | zero => simpa using zero
  | add _ _ _ _ ih ih' => intro z; rw [smul_add]; exact add _ _ (ih z) (ih' z)
  | smul _ _ _ ih => intro z; rw [smul_smul]; exact ih _

abbrev Family (s : (Σ k, I k)) := (B.multiplicity ρ s.1 : Type)

section
variable [DecidableEq (Σ k, I k)]

private def ofDirectSum : DirectSum _ (B.Family ρ) →ₗ[ℂ] V :=
  DirectSum.toModule ℂ _ _ (fun s => B.includeBlock ρ s.1 s.2)

private theorem ofDirectSum_lof (s : Σ k, I k) (x : B.Family ρ s) :
    ofDirectSum B ρ (DirectSum.lof ℂ _ _ s x) = B.includeBlock ρ s.1 s.2 x :=
  DirectSum.toModule_lof ..

private theorem projectBlock_ofDirectSum (s : Σ k, I k) :
    B.projectBlock ρ s.1 s.2 ∘ₗ ofDirectSum B ρ = DirectSum.component ℂ _ _ s := by
  apply DirectSum.linearMap_ext
  intro t
  ext x : 1
  simp only [LinearMap.comp_apply, ofDirectSum_lof]
  by_cases h : s = t
  · subst t; simp
  · rw [B.projectBlock_includeBlock_ne ρ h]
    rw [DirectSum.component.of, dite_eq_right (Ne.symm h)]

def decomposition : DirectSum _ (B.Family ρ) ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective (ofDirectSum B ρ) (by
    constructor
    · intro x y h
      apply DirectSum.ext_component ℂ
      intro s
      rw [← projectBlock_ofDirectSum]
      simp only [LinearMap.comp_apply]; rw [h]
    · intro v
      change v ∈ (ofDirectSum B ρ).range
      induction v using B.induction ρ with
      | zero => exact Submodule.zero_mem _
      | add _ _ ih ih' => exact Submodule.add_mem _ ih ih'
      | give k j x =>
        exact ⟨_, ofDirectSum_lof B ρ ⟨k, j⟩ x⟩)

theorem decomposition_lof (s : Σ k, I k) (x : B.Family ρ s) :
    B.decomposition ρ (DirectSum.lof ℂ _ _ s x) = B.includeBlock ρ s.1 s.2 x :=
  ofDirectSum_lof B ρ s x

end

/-- Linear extension. -/
def extend (l : ∀ k, I k → (B.multiplicity ρ k →ₗ[ℂ] W)) : V →ₗ[ℂ] W :=
  DirectSum.toModule ℂ _ _ (fun s => l s.1 s.2) ∘ₗ (B.decomposition ρ).symm.toLinearMap

@[simp] theorem extend_includeBlock (l : ∀ k, I k → (B.multiplicity ρ k →ₗ[ℂ] W))
    (k : K) (j : I k) (x : B.multiplicity ρ k) :
    B.extend ρ l (B.includeBlock ρ k j x) = l k j x := by
  rw [extend, ← B.decomposition_lof ρ ⟨k, j⟩ x]
  simp

theorem ext_linear {l l' : V →ₗ[ℂ] W}
    (h : ∀ k j x, l (B.includeBlock ρ k j x) = l' (B.includeBlock ρ k j x)) : l = l' := by
  ext v
  induction v using B.induction ρ with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | give => apply h

variable (σ : RationalRep O W)

def lift (l : ∀ k, B.multiplicity ρ k →ₗ[ℂ] B.multiplicity σ k) : V →ₗ[ℂ] W :=
  B.extend ρ (fun k i => B.includeBlock σ k i ∘ₗ l k)

@[simp] theorem lift_includeBlock (l : ∀ k, B.multiplicity ρ k →ₗ[ℂ] B.multiplicity σ k)
    (k : K) (i : I k) (x : B.multiplicity ρ k) :
    B.lift ρ σ l (B.includeBlock ρ k i x) = B.includeBlock σ k i (l k x) := by
  simp [lift]

theorem maps_lift (l : ∀ k, B.multiplicity ρ k →ₗ[ℂ] B.multiplicity σ k) :
    ρ.Intertwines σ (B.lift ρ σ l) := by
  intro g v
  induction v using B.induction ρ with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih']
  | give k i x => simp [act_includeBlock]

variable {ρ σ}

theorem map_includeBlock {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l)
    (k : K) (i : I k) (x : B.multiplicity ρ k) :
    l (B.includeBlock ρ k i x) = B.includeBlock σ k i (h.post (B.simple k) x) := rfl

theorem projectBlock_map {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l)
    (k : K) (i : I k) (v : V) :
    B.projectBlock σ k i (l v) = h.post (B.simple k) (B.projectBlock ρ k i v) := by
  apply B.ext_multiplicity
  intro j
  rw [← map_includeBlock, includeBlock_projectBlock, includeBlock_projectBlock]
  exact (h.project _ _).symm

variable (ρ σ)

def liftEquiv (l : ∀ k, B.multiplicity ρ k ≃ₗ[ℂ] B.multiplicity σ k) :
    V ≃ₗ[ℂ] W :=
  LinearEquiv.ofLinearMap
    (B.lift ρ σ fun k => (l k).toLinearMap)
    (B.lift σ ρ fun k => (l k).symm.toLinearMap) (by
      apply B.ext_linear σ
      simp) (by
      apply B.ext_linear ρ
      simp)

theorem maps_liftEquiv (l : ∀ k, B.multiplicity ρ k ≃ₗ[ℂ] B.multiplicity σ k) :
    ρ.Intertwines σ (B.liftEquiv ρ σ l).toLinearMap := by
  rw [liftEquiv, LinearEquiv.toLinearMap_ofLinearMap]
  apply B.maps_lift

variable [FiniteDimensional ℂ V]

theorem moment_char (k : K) (i j : I k) [Decidable (j = i)] :
    B.moment ⟨k, i, j⟩ ρ.char =
      if j = i then (finrank ℂ (B.multiplicity ρ k) : ℂ) else 0 := by
  have eb : ρ.project (B.moment ⟨k, i, j⟩) = B.includeBlock ρ k i ∘ₗ B.projectBlock ρ k j :=
    LinearMap.ext fun v => (B.includeBlock_projectBlock ρ k i j v).symm
  rw [← ρ.trace_project, eb, LinearMap.trace_comp_comm']
  split
  · next e =>
      subst j
      rw [show B.projectBlock ρ k i ∘ₗ B.includeBlock ρ k i = LinearMap.id from
        LinearMap.ext (B.projectBlock_includeBlock ρ k i), LinearMap.trace_id]
  · next e =>
      rw [show B.projectBlock ρ k j ∘ₗ B.includeBlock ρ k i = 0 from
        LinearMap.ext (B.projectBlock_includeBlock_ne ρ (by simp [e])), map_zero]

/-- Only finitely many summands occur. -/
def support : Finset K :=
  (B.basis.repr ⟨_, ρ.char_mem⟩).support.image Sigma.fst

theorem finrank_eq_zero_of_notMem {k : K} (h : k ∉ B.support ρ) (i : I k) :
    finrank ℂ (B.multiplicity ρ k) = 0 := by
  have : B.moment ⟨k, i, i⟩ ρ.char = 0 := by
    rw [B.moment_eq_repr _ ⟨_, ρ.char_mem⟩]
    exact Finsupp.notMem_support_iff.mp fun hn => h (Finset.mem_image_of_mem Sigma.fst hn)
  simpa [moment_char] using this

theorem char_sum (S : Finset K) (hS : B.support ρ ⊆ S) :
    ρ.char = ∑ p ∈ S, (finrank ℂ (B.multiplicity ρ p) : ℂ) • (B.simple p).char := by
  apply B.moment_ext ρ.char_mem
  · exact O.sum_mem fun p _ => O.smul_mem (B.simple p).char_mem _
  rintro ⟨k, i, j⟩
  have e p : (B.simple p).char = ∑ a : I p, B.coeff ⟨p, a, a⟩ := by
    ext g
    rw [MatrixRep.char_rep, Finset.sum_apply]
    rfl
  simp only [moment_char, e, map_sum, map_smul, moment_coeff]
  rw [Finset.sum_eq_single k]
  · by_cases h : j = i
    · simp [h]
    · simp [h, Ne.symm h]
  · intro p _ hp
    simp [hp]
  · intro hk
    have := B.finrank_eq_zero_of_notMem ρ (fun h => hk (hS h)) i
    simp [this]

/-- Any functional dual to the family of simple characters extracts the corresponding
multiplicity. -/
theorem on_char (k : K) [DecidableEq K] (l : Dual ℂ (G → ℂ))
    (hl : ∀ p, l (B.simple p).char = if p = k then 1 else 0) :
    l ρ.char = (finrank ℂ (B.multiplicity ρ k) : ℂ) := by
  rw [B.char_sum ρ _ (Finset.subset_insert k _)]
  simp [hl]

end PeterWeylBasis

end

end OAI.RepresentationTheory.Algebraic

namespace OAI.RepresentationTheory.Algebraic

noncomputable section

open scoped Classical TensorProduct
open Module

variable {X Y U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable {G K : Type} [Group G] {O : CoordinateRing G} {I : K → Type} [∀ k, Fintype (I k)]

structure Reductive (O : CoordinateRing G) extends RegularGroup O where
  mean : Dual ℂ (G → ℂ)
  mean_one : mean 1 = 1
  left_invariant {f : G → ℂ} : f ∈ O → ∀ g, mean (fun h => f (g*h)) = mean f

namespace PeterWeylBasis

def reductive (B : PeterWeylBasis O I) (reg : RegularGroup O)
    (k : K) (i : I k) (h : ∀ g, (B.reps k).m g = 1) :
    Reductive O where
  toRegularGroup := reg
  mean := B.moment ⟨k, i, i⟩
  mean_one := by
    have : (1 : G → ℂ) = B.coeff ⟨k, i, i⟩ :=
      funext fun g => by simp [coeff, coeffs, h]
    rw [this, moment_coeff, ite_eq_left rfl]
  left_invariant hf g := by
    rw [B.moment_left hf]
    simp [h, Matrix.one_apply]

end PeterWeylBasis

namespace Reductive

variable (R : Reductive O) (ρ : RationalRep O V) (σ : RationalRep O W)

theorem mean_const (c : ℂ) : R.mean (fun _ => c) = c := by
  rw [show (fun _ : G => c) = c • 1 by ext; simp, map_smul, R.mean_one, smul_eq_mul, mul_one]

theorem integrate_const (v : V) : integrate R.mean (fun _ => v) = v := by
  simpa [R.mean_one] using integrate_gen R.mean 1 v

theorem left_integrate {f : G → V} (hf : IsPolynomial O f) (g : G) :
    integrate R.mean (fun h => f (g*h)) = integrate R.mean f := by
  induction hf with
  | gen hs v => rw [integrate_gen, integrate_gen, R.left_invariant hs]
  | add _ _ ih ih' => rw [map_add_fun, map_add_fun, ih, ih']

theorem project_mem (v : V) : ρ.project R.mean v ∈ ρ.invariants := by
  intro g
  refine (integrate_map R.mean (ρ.poly v) (ρ g)).symm.trans ?_
  simpa only [RationalRep.mul] using! R.left_integrate (ρ.poly v) g

theorem project_of_mem {v : V} (hv : v ∈ ρ.invariants) : ρ.project R.mean v = v := by
  change integrate R.mean (fun g => ρ g v) = _
  rw [funext hv, R.integrate_const]

theorem mean_char [FiniteDimensional ℂ V] :
    R.mean ρ.char = (finrank ℂ ρ.invariants : ℂ) := by
  rw [← ρ.trace_project]
  exact LinearMap.IsProj.trace ⟨R.project_mem ρ, fun _ => R.project_of_mem ρ⟩

def average : (V →ₗ[ℂ] W) →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun l := integrate R.mean ∘ₗ LinearMap.pi (fun g => ρ.conj σ g l)
  map_add' l m := by
    ext v
    change integrate _ (fun g => ρ.conj σ g (l+m) v) = _
    simp only [map_add, LinearMap.add_apply]
    exact map_add_fun ..
  map_smul' c l := by
    ext v
    change integrate _ (fun g => ρ.conj σ g (c • l) v) = _
    simp only [map_smul, LinearMap.smul_apply]
    exact map_smul_fun ..

theorem average_apply (l : V →ₗ[ℂ] W) (v : V) :
    R.average ρ σ l v = integrate R.mean (fun g => ρ.conj σ g l v) := rfl

theorem maps_average (l : V →ₗ[ℂ] W) : ρ.Intertwines σ (R.average ρ σ l) := by
  intro g v
  rw [average_apply, average_apply, ← R.left_integrate (ρ.conj_poly σ R.toRegularGroup l _) g,
    ← integrate_map R.mean (ρ.conj_poly σ R.toRegularGroup l v)]
  simp only [RationalRep.conj_mul, RationalRep.conj_eval]

variable {ρ σ}

theorem average_of_maps {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) : R.average ρ σ l = l := by
  ext v
  simp only [average_apply, (ρ.maps_iff_conj σ l).mp h, R.integrate_const]

theorem average_pre {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) (τ : RationalRep O U)
    (m : W →ₗ[ℂ] U) :
    R.average ρ τ (m ∘ₗ l) = R.average σ τ m ∘ₗ l := by
  ext v
  simp only [LinearMap.comp_apply, average_apply, RationalRep.conj_apply, h _ _]

theorem average_post {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) (τ : RationalRep O U)
    (m : U →ₗ[ℂ] V) :
    R.average τ σ (l ∘ₗ m) = l ∘ₗ R.average τ ρ m := by
  ext u
  rw [LinearMap.comp_apply, average_apply, average_apply,
    ← integrate_map _ (τ.conj_poly ρ R.toRegularGroup m u)]
  simp only [RationalRep.conj_apply, LinearMap.comp_apply, h _ _]

include R

theorem retraction {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) (hl : Function.Injective l) :
    ∃ m, σ.Intertwines ρ m ∧ m ∘ₗ l = LinearMap.id := by
  obtain ⟨m, e⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  refine ⟨_, R.maps_average σ ρ m, ?_⟩
  rw [← R.average_pre h, e, R.average_of_maps ρ.maps_id]

theorem sectionMap {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l) (hl : Function.Surjective l) :
    ∃ m, σ.Intertwines ρ m ∧ l ∘ₗ m = LinearMap.id := by
  obtain ⟨m, e⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hl)
  refine ⟨_, R.maps_average σ ρ m, ?_⟩
  rw [← R.average_post h, e, R.average_of_maps σ.maps_id]

theorem invariants_lift {l : V →ₗ[ℂ] W} (h : ρ.Intertwines σ l)
    {w : W} (hw : w ∈ σ.invariants) (hw' : w ∈ l.range) :
    ∃ v ∈ ρ.invariants, l v = w := by
  obtain ⟨v, rfl⟩ := hw'
  exact ⟨_, R.project_mem ρ v, (h.project R.mean v).trans (R.project_of_mem σ hw)⟩

end Reductive

namespace PeterWeylBasis

variable (B : PeterWeylBasis O I) (ρ : RationalRep O V)

theorem projectBlock_multiplicity (k : K) (x : B.multiplicity ρ k) (u : I k → ℂ) (j : I k) :
    B.projectBlock ρ k j (x.val u) = u j • x := by
    conv_lhs => rw [← MatrixRep.sum_std u]
    rw [map_sum, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, map_smul]
      exact congrArg _ (B.projectBlock_includeBlock ρ k j x)
    · intro i _ hij
      rw [map_smul, map_smul]
      change _ • B.projectBlock ρ k j (B.includeBlock ρ k i x) = 0
      rw [B.projectBlock_includeBlock_ne _ (by simp [Ne.symm hij]), smul_zero]
    · simp

/-- Nonzero maps from simple representations are embeddings. -/
theorem simple_injective {k : K} {f : (I k → ℂ) →ₗ[ℂ] V}
    (h : (B.simple k).Intertwines ρ f) (hne : f ≠ 0) :
    Function.Injective f := by
  let x : B.multiplicity ρ k := ⟨f, h⟩
  have aux (u : I k → ℂ) (j : I k) : B.projectBlock ρ k j (f u) = u j • x :=
    B.projectBlock_multiplicity ρ k x u j
  intro u u' e
  have hx : x ≠ 0 := fun h0 => hne (congrArg Subtype.val h0)
  ext j
  exact smul_left_injective ℂ hx (by dsimp; rw [← aux, ← aux, e])

theorem projectBlock_simple (k : K) (u : I k → ℂ) (j : I k) :
    B.projectBlock (B.simple k) k j u = u j •
      (⟨LinearMap.id, RationalRep.maps_id _⟩ : B.multiplicity (B.simple k) k) :=
  B.projectBlock_multiplicity _ k ⟨LinearMap.id, RationalRep.maps_id _⟩ u j

theorem projectBlock_simple_ne {k p : K} (hkp : k ≠ p) (u : I p → ℂ) (j : I k) :
    B.projectBlock (B.simple p) k j u = 0 := by
  rw [← MatrixRep.sum_std u, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_smul]
  have h : B.projectBlock (B.simple p) k j (MatrixRep.std a) = 0 :=
    B.projectBlock_includeBlock_ne _ (a := a) (by simp [hkp]) ⟨LinearMap.id, RationalRep.maps_id _⟩
  rw [h, smul_zero]

theorem schur {k : K} {l : (I k → ℂ) →ₗ[ℂ] (I k → ℂ)}
    (h : (B.simple k).Intertwines (B.simple k) l) :
    ∃ c : ℂ, l = c • LinearMap.id := by
  cases isEmpty_or_nonempty (I k)
  · exact ⟨0, Subsingleton.elim ..⟩
  let j := Classical.arbitrary (I k)
  have := B.projectBlock_includeBlock (B.simple k) k j ⟨l, h⟩
  rw [B.projectBlock_simple] at this
  exact ⟨_, congrArg Subtype.val this.symm⟩

theorem schur_ne {k p : K} (hkp : k ≠ p) {l : (I k → ℂ) →ₗ[ℂ] (I p → ℂ)}
    (h : (B.simple k).Intertwines (B.simple p) l) :
    l = 0 := by
  cases isEmpty_or_nonempty (I k)
  · exact Subsingleton.elim ..
  let j := Classical.arbitrary (I k)
  have := B.projectBlock_includeBlock (B.simple p) k j ⟨l, h⟩
  rw [B.projectBlock_simple_ne hkp] at this
  exact congrArg Subtype.val this.symm

/-- Projection to a simple from a functional on the multiplicity space. -/
def detect (k : K) (d : Dual ℂ (B.multiplicity ρ k)) : V →ₗ[ℂ] (I k → ℂ) :=
  LinearMap.pi (fun j => d ∘ₗ B.projectBlock ρ k j)

theorem detect_apply (k : K) (d : Dual ℂ (B.multiplicity ρ k)) (v : V) (j : I k) :
    B.detect ρ k d v j = d (B.projectBlock ρ k j v) := rfl

theorem detect_multiplicity (k : K) (d : Dual ℂ (B.multiplicity ρ k))
    (x : B.multiplicity ρ k) (u : I k → ℂ) :
    B.detect ρ k d (x.val u) = d x • u := by
  ext j
  simp [detect_apply, projectBlock_multiplicity, mul_comm]

theorem detect_multiplicity_ne {k p : K} (hkp : k ≠ p) (d : Dual ℂ (B.multiplicity ρ k))
    (x : B.multiplicity ρ p) (u : I p → ℂ) :
    B.detect ρ k d (x.val u) = 0 := by
  ext j
  rw [detect_apply, B.projectBlock_map (RationalRep.maps_hom x), projectBlock_simple_ne _ hkp,
    map_zero, map_zero]
  rfl

theorem maps_detect (k : K) (d : Dual ℂ (B.multiplicity ρ k)) :
    ρ.Intertwines (B.simple k) (B.detect ρ k d) := by
  intro g v
  induction v using B.induction ρ with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih']
  | give p i x =>
    rw [includeBlock_apply, ← RationalRep.hom_comm]
    by_cases e : k = p
    · subst p
      rw [detect_multiplicity, detect_multiplicity, map_smul]
    · rw [detect_multiplicity_ne _ _ e, detect_multiplicity_ne _ _ e, map_zero]

end PeterWeylBasis

end

end OAI.RepresentationTheory.Algebraic
