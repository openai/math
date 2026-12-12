module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

/-!
# Galois action on ambient spaces

Elementary lemmas on automorphisms of ℂ acting on spaces, and on sets and
points defined over a given field inside ℂ. Recall that these definitions
make sense even on spaces without any geometric structure. Later files
deal with the relationship to polynomial equations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Matrix

variable {X Y Z : Type} [HasSigma X] [HasSigma Y] [HasSigma Z]

/-! ## Actions -/

@[simp] theorem twist_refl_apply (x : X) : twist (.refl _) x = x :=
  twist_refl x

@[simp] theorem twist_symm_twist (σ : GalC) (x : X) :
    twist σ.symm (twist σ x) = x := by
  rw [← twist_trans, RingEquiv.self_trans_symm, twist_refl]

@[simp] theorem twist_twist_symm (σ : GalC) (x : X) :
    twist σ (twist σ.symm x) = x := by
  rw [← twist_trans, RingEquiv.symm_trans_self, twist_refl]

/-- The permutation of a space induced by an automorphism of ℂ. -/
def twistEquiv (σ : GalC) : X ≃ X where
  toFun := twist σ
  invFun := twist σ.symm
  left_inv := twist_symm_twist _
  right_inv := twist_twist_symm _

@[simp] theorem twistEquiv_apply (σ : GalC) (x : X) :
    twistEquiv σ x = twist σ x := rfl

@[simp] theorem twistEquiv_symm (σ : GalC) :
    (twistEquiv σ : X ≃ X).symm = twistEquiv σ.symm := by ext; rfl

theorem twist_injective (σ : GalC) : Function.Injective (twist σ : X → X) :=
  (twistEquiv σ).injective

@[simp] theorem twist_inj (σ : GalC) {x y : X} : twist σ x = twist σ y ↔ x = y :=
  (twist_injective σ).eq_iff

theorem twist_surjective (σ : GalC) : Function.Surjective (twist σ : X → X) :=
  (twistEquiv σ).surjective

@[simp] theorem twist_complex (σ : GalC) (x : ℂ) : twist σ x = σ x := rfl

@[simp] theorem twist_fst (σ : GalC) (p : X × Y) : (twist σ p).1 = twist σ p.1 := rfl

@[simp] theorem twist_snd (σ : GalC) (p : X × Y) : (twist σ p).2 = twist σ p.2 := rfl

@[simp] theorem twist_prod (σ : GalC) (x : X) (y : Y) :
    twist σ (x, y) = (twist σ x, twist σ y) := rfl

@[simp] theorem twist_pi_apply {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    (σ : GalC) (f : ∀ i, A i) (i : ι) :
    twist σ f i = twist σ (f i) := rfl

@[simp] theorem twist_matrix_apply {m n : Type} (σ : GalC) (x : Matrix m n X)
    (i : m) (j : n) : twist σ x i j = twist σ (x i j) := rfl

@[simp] theorem twist_units_val (σ : GalC) (x : ℂˣ) : (twist σ x : ℂ) = σ x := rfl

@[simp] theorem twist_gl_val {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    (twist σ x : Matrix n n ℂ) = twist σ (x : Matrix n n ℂ) := rfl

theorem twist_matrix_eq_map {m n : Type} (σ : GalC) (x : Matrix m n ℂ) :
    twist σ x = x.map σ := rfl

theorem twist_gl_eq_map {n : Type} [Fintype n] [DecidableEq n] (σ : GalC) (x : GL n ℂ) :
    twist σ x = GeneralLinearGroup.map σ.toRingHom x := rfl

/-! ## Algebraic operations -/

/-- The action preserves addition. -/
class TwistAdd (X : Type) [HasSigma X] [Add X] : Prop where
  twist_add : ∀ (σ : GalC) (x y : X), twist σ (x + y) = twist σ x + twist σ y

/-- The action preserves multiplication. -/
@[to_additive existing]
class TwistMul (X : Type) [HasSigma X] [Mul X] : Prop where
  twist_mul : ∀ (σ : GalC) (x y : X), twist σ (x * y) = twist σ x * twist σ y

export TwistMul (twist_mul)
export TwistAdd (twist_add)

attribute [simp] twist_mul twist_add

/-- The multiplicative equivalence induced by an automorphism of ℂ. -/
@[to_additive /-- The additive equivalence induced by an automorphism of ℂ. -/]
def twistMulEquiv [Mul X] [TwistMul X] (σ : GalC) : X ≃* X where
  __ := twistEquiv σ
  map_mul' := twist_mul _

@[to_additive (attr := simp)] theorem twistMulEquiv_apply [Mul X] [TwistMul X]
    (σ : GalC) (x : X) : twistMulEquiv σ x = twist σ x := rfl

/-- The ring equivalence induced by an automorphism of ℂ. -/
def twistRingEquiv [Add X] [Mul X] [TwistAdd X] [TwistMul X] (σ : GalC) :
    X ≃+* X where
  __ := twistMulEquiv σ
  map_add' := twist_add _

@[simp] theorem twistRingEquiv_apply [Add X] [Mul X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (x : X) : twistRingEquiv σ x = twist σ x := rfl

@[to_additive (attr := simp)] theorem twist_one [Monoid X] [TwistMul X] (σ : GalC) :
    twist σ (1 : X) = 1 :=
  map_one (twistMulEquiv σ : X ≃* X)

@[to_additive (attr := simp)] theorem twist_inv [Group X] [TwistMul X] (σ : GalC) (x : X) :
    twist σ x⁻¹ = (twist σ x)⁻¹ :=
  map_inv (twistMulEquiv σ) x

@[to_additive (attr := simp)] theorem twist_div [Group X] [TwistMul X] (σ : GalC) (x y : X) :
    twist σ (x / y) = twist σ x / twist σ y :=
  map_div (twistMulEquiv σ) x y

@[to_additive (attr := simp)] theorem twist_pow [Monoid X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℕ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_pow (twistMulEquiv σ) x n

@[to_additive (attr := simp)] theorem twist_zpow [Group X] [TwistMul X]
    (σ : GalC) (x : X) (n : ℤ) : twist σ (x ^ n) = twist σ x ^ n :=
  map_zpow (twistMulEquiv σ) x n

@[to_additive (attr := simp)] theorem twist_finsetProd [CommMonoid X] [TwistMul X] {ι : Type*}
    (σ : GalC) (s : Finset ι) (f : ι → X) :
    twist σ (∏ i ∈ s, f i) = ∏ i ∈ s, twist σ (f i) :=
  map_prod (twistMulEquiv σ) f s

instance : TwistMul ℂ where
  twist_mul σ := map_mul σ

instance : TwistAdd ℂ where
  twist_add σ := map_add σ

@[to_additive] instance [Mul X] [Mul Y] [TwistMul X] [TwistMul Y] :
    TwistMul (X × Y) where
  twist_mul σ x y := Prod.ext (twist_mul σ x.1 y.1) (twist_mul σ x.2 y.2)

@[to_additive] instance {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    [∀ i, Mul (A i)] [∀ i, TwistMul (A i)] : TwistMul (∀ i, A i) where
  twist_mul σ x y := funext fun i => twist_mul σ (x i) (y i)

instance : TwistMul ℂˣ where
  twist_mul σ := map_mul (Units.map σ.toRingHom.toMonoidHom)

section Matrices

variable {l m n : Type}

instance [Add X] [TwistAdd X] : TwistAdd (Matrix m n X) :=
  inferInstanceAs (TwistAdd (m → n → X))

@[simp] theorem twist_matrix_mul [Fintype m] [AddCommMonoid X] [Mul X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix l m X) (b : Matrix m n X) :
    twist σ (a * b) = twist σ a * twist σ b := by
  ext
  simp only [Matrix.mul_apply, twist_matrix_apply, twist_finsetSum, twist_mul]

instance [Fintype n] [AddCommMonoid X] [Mul X] [TwistAdd X] [TwistMul X] :
    TwistMul (Matrix n n X) where
  twist_mul := twist_matrix_mul

instance [Fintype n] [DecidableEq n] : TwistMul (GL n ℂ) where
  twist_mul σ := map_mul (GeneralLinearGroup.map σ.toRingHom)

@[simp] theorem twist_matrix_mulVec [Fintype n] [Semiring X] [TwistAdd X] [TwistMul X]
    (σ : GalC) (a : Matrix m n X) (v : n → X) :
    twist σ (a *ᵥ v) = twist σ a *ᵥ twist σ v :=
  funext fun i => (twistRingEquiv σ).toRingHom.map_mulVec a v i

theorem twist_matrix_det [Fintype n] [DecidableEq n] [CommRing X]
    [TwistAdd X] [TwistMul X] (σ : GalC) (a : Matrix n n X) :
    twist σ a.det = (twist σ a).det :=
  (twistRingEquiv σ).toRingHom.map_det a

@[simp] theorem twist_matrix_transpose (σ : GalC) (a : Matrix m n X) :
    twist σ aᵀ = (twist σ a)ᵀ := rfl

@[simp] theorem twist_gl_smul [Fintype n] [DecidableEq n]
    (σ : GalC) (g : GL n ℂ) (v : n → ℂ) :
    twist σ (g • v) = twist σ g • twist σ v :=
  twist_matrix_mulVec σ g.val v

end Matrices

/-! ## Fixing a field -/

variable {K L : Type} [Field K] [Field L] [Algebra K ℂ] [Algebra L ℂ]

theorem Fixes.refl (K : Type) [Field K] [Algebra K ℂ] :
    Fixes (.refl _) K := fun _ => rfl

theorem Fixes.symm {σ : GalC} (h : Fixes σ K) : Fixes σ.symm K := by
  intro x
  exact σ.injective ((σ.apply_symm_apply _).trans (h x).symm)

theorem Fixes.trans {σ τ : GalC} (h : Fixes σ K) (h' : Fixes τ K) :
    Fixes (σ.trans τ) K := by
  intro x
  rw [RingEquiv.trans_apply, h, h']

theorem Fixes.of_range_subset {σ : GalC} (hσ : Fixes σ L)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    Fixes σ K := by
  intro x
  obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
  rw [← hy]
  exact hσ y

theorem Fixes.of_tower (K : Type) [Field K] [Algebra K ℂ]
    [Algebra K L] [IsScalarTower K L ℂ] {σ : GalC} (h : Fixes σ L) :
    Fixes σ K := by
  intro x
  rw [IsScalarTower.algebraMap_apply K L ℂ]
  exact h _

@[simp] theorem Fixes.rat (σ : GalC) : Fixes σ ℚ := by
  intro x
  rw [eq_ratCast, map_ratCast]

theorem fixes_complex_iff {σ : GalC} : Fixes σ ℂ ↔ σ = .refl _ :=
  ⟨fun h => RingEquiv.ext h, by rintro rfl; exact Fixes.refl _⟩

theorem fixes_algEquiv (e : ℂ ≃ₐ[K] ℂ) : Fixes e.toRingEquiv K := e.commutes

/-- View an automorphism fixing a field as an algebra automorphism. -/
def Fixes.algEquiv {σ : GalC} (h : Fixes σ K) : ℂ ≃ₐ[K] ℂ where
  __ := σ
  commutes' := h

/-! ## Change of field -/

theorem IsRationalPoint.mono_range {x : X} (hx : IsRationalPoint K x)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_range_subset h)

theorem DefinedOver.mono_range {s : Set X} (hs : DefinedOver K s)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_range_subset h)

theorem EquivariantOver.mono_range {f : X → Y} (hf : EquivariantOver K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)

theorem RationalOn.mono_range {s : Set X} {f : s → Y} (hf : RationalOn K f)
    (h : Set.range (algebraMap K ℂ) ⊆ Set.range (algebraMap L ℂ)) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_range_subset h)

section

variable (L) [Algebra K L] [IsScalarTower K L ℂ]

theorem IsRationalPoint.mono {x : X} (hx : IsRationalPoint K x) :
    IsRationalPoint L x :=
  fun σ hσ => hx σ (hσ.of_tower K)

theorem DefinedOver.mono {s : Set X} (hs : DefinedOver K s) :
    DefinedOver L s :=
  fun σ hσ => hs σ (hσ.of_tower K)

theorem EquivariantOver.mono {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver L f :=
  fun σ hσ => hf σ (hσ.of_tower K)

theorem RationalOn.mono {s : Set X} {f : s → Y} (hf : RationalOn K f) :
    RationalOn L f :=
  fun σ hσ => hf σ (hσ.of_tower K)

end

theorem IsRationalPoint.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {x : X} (hx : IsRationalPoint ℚ x) : IsRationalPoint K x :=
  fun σ _ => hx σ (.rat σ)

theorem DefinedOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} (hs : DefinedOver ℚ s) : DefinedOver K s :=
  fun σ _ => hs σ (.rat σ)

theorem EquivariantOver.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {f : X → Y} (hf : EquivariantOver ℚ f) : EquivariantOver K f :=
  fun σ _ => hf σ (.rat σ)

theorem RationalOn.of_rat (K : Type) [Field K] [Algebra K ℂ]
    {s : Set X} {f : s → Y} (hf : RationalOn ℚ f) : RationalOn K f :=
  fun σ _ => hf σ (.rat σ)

@[simp] theorem isRationalPoint_complex (x : X) : IsRationalPoint ℂ x := by
  intro σ h
  rw [fixes_complex_iff.mp h, twist_refl]

@[simp] theorem definedOver_complex (s : Set X) : DefinedOver ℂ s := by
  intro σ h x hx
  rwa [fixes_complex_iff.mp h, twist_refl]

@[simp] theorem equivariantOver_complex (f : X → Y) : EquivariantOver ℂ f := by
  intro σ h x
  rw [fixes_complex_iff.mp h, twist_refl, twist_refl]

@[simp] theorem rationalOn_complex {s : Set X} (f : s → Y) : RationalOn ℂ f := by
  intro σ h
  rw [fixes_complex_iff.mp h]
  intro x hx hx'
  rw [twist_refl]
  exact congrArg f (Subtype.ext (twist_refl _).symm)

/-! ## Sets -/

@[simp] theorem definedOver_univ : DefinedOver K (univ : Set X) :=
  fun _ _ _ _ => mem_univ _

@[simp] theorem definedOver_empty : DefinedOver K (∅ : Set X) :=
  fun _ _ _ h => h

variable {s t : Set X}

theorem DefinedOver.twist_mem_iff (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) {x : X} :
    twist σ x ∈ s ↔ x ∈ s :=
  ⟨fun hx => by simpa using hs σ.symm h.symm hx, fun hx => hs σ h hx⟩

theorem DefinedOver.preimage_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ ⁻¹' s = s :=
  Set.ext fun _ => hs.twist_mem_iff h

theorem DefinedOver.image_twist (hs : DefinedOver K s) {σ : GalC} (h : Fixes σ K) :
    twist σ '' s = s := by
  calc
    _ = twist σ '' (twist σ ⁻¹' s) := by rw [hs.preimage_twist h]
    _ = _ := image_preimage_eq _ (twist_surjective σ)

theorem DefinedOver.compl (hs : DefinedOver K s) : DefinedOver K sᶜ :=
  fun _ h _ hx => mt (hs.twist_mem_iff h).mp hx

theorem DefinedOver.inter (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∩ t) :=
  fun σ h _ hx => ⟨hs σ h hx.1, ht σ h hx.2⟩

theorem DefinedOver.union (hs : DefinedOver K s) (ht : DefinedOver K t) :
    DefinedOver K (s ∪ t) :=
  fun σ h _ hx => Or.imp (fun h' => hs σ h h') (fun h' => ht σ h h') hx

theorem definedOver_iInter {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋂ i, u i) :=
  fun σ h _ hx => mem_iInter.mpr fun i => hu i σ h (mem_iInter.mp hx i)

theorem definedOver_iUnion {ι : Sort*} {u : ι → Set X} (hu : ∀ i, DefinedOver K (u i)) :
    DefinedOver K (⋃ i, u i) := by
  intro σ h x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, hu i σ h hi⟩

theorem DefinedOver.prod {u : Set Y} (hs : DefinedOver K s) (hu : DefinedOver K u) :
    DefinedOver K (s ×ˢ u) :=
  fun σ h _ hx => ⟨hs σ h hx.1, hu σ h hx.2⟩

theorem DefinedOver.image {f : X → Y} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f '' s) := by
  intro σ h
  rintro _ ⟨x, hx, rfl⟩
  rw [hf σ h]
  exact ⟨_, hs σ h hx, rfl⟩

theorem DefinedOver.preimage {f : Y → X} (hs : DefinedOver K s) (hf : EquivariantOver K f) :
    DefinedOver K (f ⁻¹' s) := by
  intro σ h y hy
  change f (twist σ y) ∈ s
  rw [← hf σ h]
  exact hs σ h hy

theorem definedOver_singleton_iff {x : X} : DefinedOver K {x} ↔ IsRationalPoint K x := by
  constructor
  · intro h σ hσ
    exact h σ hσ (mem_singleton _)
  · intro h σ hσ
    rintro _ rfl
    exact h σ hσ

theorem DefinedOver.of_isRationalPoint (h : ∀ x ∈ s, IsRationalPoint K x) : DefinedOver K s := by
  intro σ hσ x hx
  rwa [h x hx σ hσ]

theorem DefinedOver.range {f : s → Y} (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Set.range f) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  exact ⟨_, (hf σ h x hx (hs σ h hx)).symm⟩

theorem DefinedOver.preimage_on {u : Set Y} {f : s → Y} (hu : DefinedOver K u)
    (hs : DefinedOver K s) (hf : RationalOn K f) :
    DefinedOver K (Subtype.val '' (f ⁻¹' u)) := by
  intro σ h
  rintro _ ⟨⟨x, hx⟩, hx', rfl⟩
  refine ⟨⟨_, hs σ h hx⟩, ?_, rfl⟩
  rw [mem_preimage, ← hf σ h x hx]
  exact hu σ h hx'

/-! ## Points -/

theorem IsRationalPoint.map {f : X → Y} {x : X} (hx : IsRationalPoint K x)
    (hf : EquivariantOver K f) : IsRationalPoint K (f x) := by
  intro σ h
  rw [hf σ h, hx σ h]

theorem RationalOn.isRationalPoint {f : s → Y} (hf : RationalOn K f)
    {x : s} (hx : IsRationalPoint K x.val) : IsRationalPoint K (f x) := by
  intro σ h
  have hm : twist σ x.val ∈ s := by rw [hx σ h]; exact x.prop
  exact (hf σ h x.val x.prop hm).trans (congrArg f (Subtype.ext (hx σ h)))

theorem isRationalPoint_algebraMap (x : K) :
    IsRationalPoint K (algebraMap K ℂ x) :=
  fun _ h => h x

@[to_additive (attr := simp)] theorem isRationalPoint_one [Monoid X] [TwistMul X] :
    IsRationalPoint K (1 : X) :=
  fun σ _ => twist_one σ

@[to_additive] theorem IsRationalPoint.mul [Mul X] [TwistMul X]
    {x y : X} (hx : IsRationalPoint K x) (hy : IsRationalPoint K y) :
    IsRationalPoint K (x * y) := by
  intro σ h
  rw [twist_mul, hx σ h, hy σ h]

@[to_additive] theorem IsRationalPoint.inv [Group X] [TwistMul X] {x : X}
    (hx : IsRationalPoint K x) : IsRationalPoint K x⁻¹ := by
  intro σ h
  rw [twist_inv, hx σ h]

theorem isRationalPoint_prod_iff {x : X × Y} :
    IsRationalPoint K x ↔ IsRationalPoint K x.1 ∧ IsRationalPoint K x.2 :=
  ⟨fun h => ⟨fun σ hσ => congrArg Prod.fst (h σ hσ), fun σ hσ => congrArg Prod.snd (h σ hσ)⟩,
    fun h σ hσ => Prod.ext (h.1 σ hσ) (h.2 σ hσ)⟩

theorem isRationalPoint_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)] {x : ∀ i, A i} :
    IsRationalPoint K x ↔ ∀ i, IsRationalPoint K (x i) :=
  ⟨fun h i σ hσ => congrFun (h σ hσ) i,
    fun h σ hσ => funext fun i => h i σ hσ⟩

theorem isRationalPoint_matrix_iff {m n : Type} {a : Matrix m n X} :
    IsRationalPoint K a ↔ ∀ i j, IsRationalPoint K (a i j) :=
  isRationalPoint_pi_iff.trans (forall_congr' fun _ => isRationalPoint_pi_iff)

theorem isRationalPoint_units_iff {x : ℂˣ} :
    IsRationalPoint K x ↔ IsRationalPoint K (x : ℂ) :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩

theorem isRationalPoint_gl_iff {n : Type} [Fintype n] [DecidableEq n] {g : GL n ℂ} :
    IsRationalPoint K g ↔ IsRationalPoint K g.val :=
  ⟨fun h σ hσ => congrArg Units.val (h σ hσ),
    fun h σ hσ => Units.ext (h σ hσ)⟩

/-! ## Functions -/

theorem equivariantOver_id : EquivariantOver K (id : X → X) :=
  fun _ _ _ => rfl

theorem equivariantOver_const {y : Y} (hy : IsRationalPoint K y) :
    EquivariantOver K (fun _ : X => y) :=
  fun σ h _ => hy σ h

theorem EquivariantOver.comp {f : X → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : EquivariantOver K f) :
    EquivariantOver K (g ∘ f) :=
  fun σ h x => (hg σ h (f x)).trans (congrArg g (hf σ h x))

theorem equivariantOver_prod_iff {f : X → Y × Z} :
    EquivariantOver K f ↔ EquivariantOver K (fun x => (f x).1) ∧
      EquivariantOver K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x => congrArg Prod.fst (h σ hσ x),
    fun σ hσ x => congrArg Prod.snd (h σ hσ x)⟩,
    fun h σ hσ x => Prod.ext (h.1 σ hσ x) (h.2 σ hσ x)⟩

theorem equivariantOver_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : X → (∀ i, A i)} :
    EquivariantOver K f ↔ ∀ i, EquivariantOver K (fun x => f x i) :=
  ⟨fun h i σ hσ x => congrFun (h σ hσ x) i,
    fun h σ hσ x => funext fun i => h i σ hσ x⟩

@[to_additive] theorem EquivariantOver.mul [Mul Y] [TwistMul Y]
    {f g : X → Y} (hf : EquivariantOver K f) (hg : EquivariantOver K g) :
    EquivariantOver K (fun x => f x * g x) := by
  intro σ h x
  rw [twist_mul, hf σ h, hg σ h]

@[to_additive] theorem EquivariantOver.inv [Group Y] [TwistMul Y]
    {f : X → Y} (hf : EquivariantOver K f) :
    EquivariantOver K (fun x => (f x)⁻¹) := by
  intro σ h x
  rw [twist_inv, hf σ h]

theorem EquivariantOver.restrict {f : X → Y} (hf : EquivariantOver K f) (s : Set X) :
    RationalOn K (s.domRestrict f) :=
  fun σ h x _ _ => hf σ h x

theorem rationalOn_val : RationalOn K (Subtype.val : s → X) :=
  equivariantOver_id.restrict s

theorem rationalOn_const {y : Y} (hy : IsRationalPoint K y) :
    RationalOn K (fun _ : s => y) :=
  (equivariantOver_const hy).restrict s

/-- Reformulation avoiding dependent pairs in the conclusion. -/
theorem rationalOn_iff {f : s → Y} :
    RationalOn K f ↔ ∀ σ : GalC, Fixes σ K → ∀ ⦃x x' : s⦄,
      twist σ x.val = x'.val → twist σ (f x) = f x' := by
  constructor
  · intro h σ hσ
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ (e : twist σ x = x')
    subst x'
    exact h σ hσ x hx hx'
  · intro h σ hσ x hx hx'
    exact h σ hσ rfl

theorem RationalOn.twist_eq {f : s → Y} (hf : RationalOn K f)
    {σ : GalC} (hσ : Fixes σ K) {x x' : s} (h : twist σ x.val = x'.val) :
    twist σ (f x) = f x' :=
  rationalOn_iff.mp hf σ hσ h

theorem RationalOn.comp {u : Set Y} {f : s → u} {g : u → Z}
    (hg : RationalOn K g) (hf : RationalOn K (fun x => (f x).val)) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun _ hσ _ _ h => hg.twist_eq hσ (hf.twist_eq hσ h)

theorem RationalOn.subset {f : s → Y} (hf : RationalOn K f) (h : t ⊆ s) :
    RationalOn K (f ∘ Set.inclusion h) :=
  hf.comp rationalOn_val

theorem EquivariantOver.comp_rationalOn {f : s → Y} {g : Y → Z}
    (hg : EquivariantOver K g) (hf : RationalOn K f) :
    RationalOn K (g ∘ f) :=
  rationalOn_iff.mpr fun σ hσ x _ h =>
    (hg σ hσ (f x)).trans (congrArg g (hf.twist_eq hσ h))

theorem rationalOn_prod_iff {f : s → Y × Z} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).1) ∧ RationalOn K (fun x => (f x).2) :=
  ⟨fun h => ⟨fun σ hσ x hx hx' => congrArg Prod.fst (h σ hσ x hx hx'),
    fun σ hσ x hx hx' => congrArg Prod.snd (h σ hσ x hx hx')⟩,
    fun h σ hσ x hx hx' => Prod.ext (h.1 σ hσ x hx hx') (h.2 σ hσ x hx hx')⟩

theorem rationalOn_pi_iff {ι : Type} {A : ι → Type} [∀ i, HasSigma (A i)]
    {f : s → (∀ i, A i)} :
    RationalOn K f ↔ ∀ i, RationalOn K (fun x => f x i) :=
  ⟨fun h i σ hσ x hx hx' => congrFun (h σ hσ x hx hx') i,
    fun h σ hσ x hx hx' => funext fun i => h i σ hσ x hx hx'⟩

theorem rationalOn_matrix_iff {m n : Type} {f : s → Matrix m n Y} :
    RationalOn K f ↔ ∀ i j, RationalOn K (fun x => f x i j) :=
  rationalOn_pi_iff.trans (forall_congr' fun _ => rationalOn_pi_iff)

theorem rationalOn_gl_iff {n : Type} [Fintype n] [DecidableEq n] {f : s → GL n ℂ} :
    RationalOn K f ↔ RationalOn K (fun x => (f x).val) :=
  ⟨fun h σ hσ x hx hx' => congrArg Units.val (h σ hσ x hx hx'),
    fun h σ hσ x hx hx' => Units.ext (h σ hσ x hx hx')⟩

@[to_additive] theorem RationalOn.mul [Mul Y] [TwistMul Y]
    {f g : s → Y} (hf : RationalOn K f) (hg : RationalOn K g) :
    RationalOn K (fun x => f x * g x) := by
  intro σ h x hx hx'
  rw [twist_mul, hf σ h x hx hx', hg σ h x hx hx']

@[to_additive] theorem RationalOn.inv [Group Y] [TwistMul Y]
    {f : s → Y} (hf : RationalOn K f) :
    RationalOn K (fun x => (f x)⁻¹) := by
  intro σ h x hx hx'
  rw [twist_inv, hf σ h x hx hx']

end OAI.NumberTheory.Transcendence.Groups
