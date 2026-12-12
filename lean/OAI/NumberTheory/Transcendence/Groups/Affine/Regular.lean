module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs

/-!
# Regular maps

This file develops the basic API for regular maps (morphisms of preaffine
spaces, in particular of affine varieties), including how they interact
with products, subsets, units and basic matrix operations.

Often `fun_prop` can dispatch regularity goals directly. In situations where
it struggles, notably around matrices or units, the lemmas
`regular_matrix`, `Regular.matrix_apply`, `regular_units_iff` and
`Regular.units_val` may be useful.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

/-! ## Basics -/

theorem regular_id : Regular (id : X → X) :=
  fun _ hg => hg

@[fun_prop] theorem regular_id' : Regular (fun x : X => x) := regular_id

@[fun_prop] theorem regular_const {y : Y} : Regular (fun _ : X => y) :=
  fun g _ => (coords X).algebraMap_mem (g y)

theorem Regular.comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular (g ∘ f) :=
  fun _ hp => hf (hg hp)

@[fun_prop] theorem Regular.comp' {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) : Regular fun x => g (f x) :=
  hg.comp hf

theorem Regular.congr {f g : X → Y} (hf : Regular f) (h : ∀ x, f x = g x) :
    Regular g :=
  funext h ▸ hf

@[simp] theorem point_apply (x : X) (f : coords X) : point x f = f.val x := rfl

@[simp] theorem Regular.pull_apply {f : X → Y} (hf : Regular f)
    (p : coords Y) (x : X) : (hf.pull p).val x = p.val (f x) :=
  rfl

theorem Regular.point_comp_pull {f : X → Y} (hf : Regular f) (x : X) :
    (point x).comp hf.pull = point (f x) :=
  rfl

theorem Regular.pull_comp {f : X → Y} {g : Y → Z}
    (hg : Regular g) (hf : Regular f) :
    (hg.comp hf).pull = hf.pull.comp hg.pull :=
  rfl

@[simp] theorem pull_id :
    (regular_id (X := X)).pull = AlgHom.id ℂ (coords X) := rfl

omit [Preaffine X] [Preaffine Y] in
@[simp] theorem functionPull_apply (f : X → Y) (g : Y → ℂ) (x : X) :
    functionPull f g x = g (f x) := rfl

theorem regular_iff_le_comap {f : X → Y} :
    Regular f ↔ coords Y ≤ (coords X).comap (functionPull f) :=
  .rfl

theorem regular_iff_map_le {f : X → Y} :
    Regular f ↔ (coords Y).map (functionPull f) ≤ coords X :=
  regular_iff_le_comap.trans Subalgebra.map_le.symm

/-- Regular functions into the line are exactly coordinates. -/
theorem regular_iff {f : X → ℂ} : Regular f ↔ f ∈ coords X := by
  constructor
  · intro hf
    have h : (id : ℂ → ℂ) ∈ coords ℂ :=
      Algebra.subset_adjoin (mem_singleton _)
    exact hf h
  · intro hf
    apply regular_iff_le_comap.mpr
    apply Algebra.adjoin_le
    rintro _ rfl
    exact hf

theorem Regular.mem_coords {f : X → ℂ} (hf : Regular f) : f ∈ coords X :=
  regular_iff.mp hf

theorem regular_coord (f : coords X) : Regular f.val :=
  regular_iff.mpr f.property

/-- Bundle a regular scalar function as a coordinate. -/
def Regular.coord {f : X → ℂ} (hf : Regular f) : coords X := ⟨f, hf.mem_coords⟩

@[simp] theorem Regular.coord_val {f : X → ℂ} (hf : Regular f) : hf.coord.val = f := rfl

/-- Check regularity on generators. -/
theorem regular_of_generators {f : X → Y} {s : Set (Y → ℂ)}
    (hs : coords Y ≤ Algebra.adjoin ℂ s)
    (h : ∀ g ∈ s, Regular (fun x => g (f x))) : Regular f :=
  regular_iff_le_comap.mpr <| hs.trans <| Algebra.adjoin_le fun g hg => (h g hg).mem_coords

/-! ## Products -/

@[fun_prop] theorem regular_fst : Regular (Prod.fst : X × Y → X) :=
  regular_iff_map_le.mpr le_sup_left

@[fun_prop] theorem regular_snd : Regular (Prod.snd : X × Y → Y) :=
  regular_iff_map_le.mpr le_sup_right

theorem Regular.fst {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).1 := regular_fst.comp hf

theorem Regular.snd {f : X → Y × Z} (hf : Regular f) :
    Regular fun x => (f x).2 := regular_snd.comp hf

@[fun_prop] theorem Regular.prodMk {f : X → Y} {g : X → Z}
    (hf : Regular f) (hg : Regular g) : Regular fun x => (f x, g x) :=
  regular_iff_le_comap.mpr <| sup_le
    (Subalgebra.map_le.mpr fun _ h => hf h)
    (Subalgebra.map_le.mpr fun _ h => hg h)

theorem regular_prod_iff {f : X → Y × Z} :
    Regular f ↔ Regular (fun x => (f x).1) ∧ Regular (fun x => (f x).2) :=
  ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

@[fun_prop] theorem regular_prod_swap : Regular (Prod.swap : X × Y → Y × X) :=
  regular_snd.prodMk regular_fst

section Pi

variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]

@[fun_prop] theorem regular_apply (i : ι) : Regular fun x : ∀ i, A i => x i :=
  regular_iff_map_le.mpr (le_iSup (fun i => (coords (A i)).map
    (functionPull (fun x : ∀ i, A i => x i))) i)

theorem Regular.apply {f : X → (∀ i, A i)} (hf : Regular f) (i : ι) :
    Regular fun x => f x i :=
  (regular_apply i).comp hf

@[fun_prop] theorem regular_pi {f : X → (∀ i, A i)} (h : ∀ i, Regular (fun x => f x i)) :
    Regular f :=
  regular_iff_le_comap.mpr <| iSup_le fun i => Subalgebra.map_le.mpr fun _ hg => h i hg

theorem regular_pi_iff {f : X → (∀ i, A i)} :
    Regular f ↔ ∀ i, Regular (fun x => f x i) :=
  ⟨fun h => h.apply, regular_pi⟩

end Pi

/-! ## Induced structures and subtypes -/

/-- `f` induces the preaffine structure on its source. -/
def ZInducing (f : X → Y) : Prop :=
  coords X = (coords Y).map (functionPull f)

theorem ZInducing.regular {f : X → Y} (hf : ZInducing f) : Regular f :=
  regular_iff_map_le.mpr (le_of_eq hf.symm)

theorem ZInducing.exists_extend {f : X → Y} (hf : ZInducing f)
    {g : X → ℂ} (hg : Regular g) : ∃ h : Y → ℂ, Regular h ∧ h ∘ f = g := by
  have h : g ∈ (coords Y).map (functionPull f) := hf ▸ hg.mem_coords
  obtain ⟨h, hreg, heq⟩ := Subalgebra.mem_map.mp h
  exact ⟨h, regular_iff.mpr hreg, heq⟩

theorem ZInducing.surjective_pull {f : X → Y} (hf : ZInducing f) :
    Function.Surjective hf.regular.pull := by
  intro g
  obtain ⟨h, hreg, heq⟩ := hf.exists_extend (regular_coord g)
  exact ⟨hreg.coord, Subtype.ext heq⟩

theorem Regular.zInducing_iff {f : X → Y} (hf : Regular f) :
    ZInducing f ↔ Function.Surjective hf.pull := by
  refine ⟨fun h => h.surjective_pull, fun h => le_antisymm ?_ (regular_iff_map_le.mp hf)⟩
  intro g hg
  obtain ⟨p, hp⟩ := h ⟨g, hg⟩
  exact Subalgebra.mem_map.mpr ⟨p.val, p.property, congrArg Subtype.val hp⟩

theorem ZInducing.regular_iff {g : Y → Z} (hg : ZInducing g) {f : X → Y} :
    Regular f ↔ Regular (g ∘ f) := by
  refine ⟨fun h => hg.regular.comp h, fun h p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hg.exists_extend (Groups.regular_iff.mpr hp)
  exact h hq.mem_coords

theorem ZInducing.comp {f : X → Y} {g : Y → Z}
    (hg : ZInducing g) (hf : ZInducing f) : ZInducing (g ∘ f) := by
  refine (hg.regular.comp hf.regular).zInducing_iff.mpr ?_
  exact hf.surjective_pull.comp hg.surjective_pull

theorem zInducing_id : ZInducing (id : X → X) :=
  regular_id.zInducing_iff.mpr (fun x => ⟨x, rfl⟩)

theorem zInducing_subtype_val {p : X → Prop} : ZInducing (@Subtype.val X p) := rfl

@[fun_prop] theorem regular_subtype_val {p : X → Prop} : Regular (@Subtype.val X p) :=
  zInducing_subtype_val.regular

@[fun_prop] theorem Regular.subtype_mk {p : Y → Prop} {f : X → Y}
    (hf : Regular f) (h : ∀ x, p (f x)) :
    Regular fun x => (⟨f x, h x⟩ : Subtype p) :=
  zInducing_subtype_val.regular_iff.mpr hf

theorem Regular.subtype_val {p : Y → Prop} {f : X → Subtype p}
    (hf : Regular f) : Regular (fun x => (f x).val) :=
  regular_subtype_val.comp hf

theorem regular_subtype_iff {p : Y → Prop} {f : X → Subtype p} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  zInducing_subtype_val.regular_iff

@[fun_prop] theorem Regular.restrict {f : X → Y} (hf : Regular f) (s : Set X) :
    Regular (s.domRestrict f) :=
  hf.comp regular_subtype_val

@[fun_prop] theorem Regular.codRestrict {f : X → Y} (hf : Regular f) {s : Set Y}
    (h : ∀ x, f x ∈ s) : Regular (s.codRestrict f h) :=
  hf.subtype_mk h

@[fun_prop] theorem Regular.mapsTo_restrict {f : X → Y} (hf : Regular f)
    {s : Set X} {t : Set Y} (h : MapsTo f s t) :
    Regular (MapsTo.restrict f s t h) :=
  regular_subtype_iff.mpr (hf.restrict s)

@[fun_prop] theorem regular_inclusion {s t : Set X} (h : s ⊆ t) :
    Regular (inclusion h) :=
  regular_subtype_iff.mpr regular_subtype_val

theorem regular_on_iff {s : Set X} {f : s → ℂ} :
    Regular f ↔ ∃ g : X → ℂ, Regular g ∧ ∀ x : s, g x.val = f x := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := zInducing_subtype_val.exists_extend hf
    exact ⟨g, hg, fun _ => rfl⟩
  · rintro ⟨g, hg, h⟩
    exact (hg.restrict s).congr h

/-! ## Units -/

section Units

variable [Monoid Y]

theorem zInducing_units : ZInducing (fun x : Yˣ => ((x : Y), (↑(x⁻¹) : Y))) := rfl

theorem regular_units_iff {f : X → Yˣ} :
    Regular f ↔ Regular (fun x => (f x : Y)) ∧ Regular (fun x => (↑((f x)⁻¹) : Y)) :=
  zInducing_units.regular_iff.trans regular_prod_iff

@[fun_prop] theorem regular_units_val : Regular (fun x : Yˣ => (x : Y)) :=
  zInducing_units.regular.fst

@[fun_prop] theorem regular_units_inv : Regular (@Units.inv Y _) :=
  zInducing_units.regular.snd

theorem Regular.units_val {f : X → Yˣ} (hf : Regular f) : Regular (fun x => (f x : Y)) :=
  regular_units_val.comp hf

@[fun_prop] theorem Regular.units_mk {f g : X → Y}
    (hf : Regular f) (hg : Regular g)
    (h₁ : ∀ x, f x * g x = 1) (h₂ : ∀ x, g x * f x = 1) :
    Regular fun x => Units.mk (f x) (g x) (h₁ x) (h₂ x) :=
  regular_units_iff.mpr ⟨hf, hg⟩

end Units

/-! ## Operations -/

/-- Regularity of addition as an operation. -/
class RegularAdd (X : Type) [Preaffine X] [Add X] : Prop where
  regular_add : Regular (fun p : X × X => p.1 + p.2)

/-- Regularity of negation as an operation. -/
class RegularNeg (X : Type) [Preaffine X] [Neg X] : Prop where
  regular_neg : Regular (fun x : X => -x)

/-- Regularity of multiplication as an operation. -/
@[to_additive existing]
class RegularMul (X : Type) [Preaffine X] [Mul X] : Prop where
  regular_mul : Regular (fun p : X × X => p.1 * p.2)

/-- Regularity of inversion as an operation. -/
@[to_additive existing]
class RegularInv (X : Type) [Preaffine X] [Inv X] : Prop where
  regular_inv : Regular (fun x : X => x⁻¹)

/-- Regularity of scalar multiplication as an operation. -/
class RegularSMul (X Y : Type) [Preaffine X] [Preaffine Y] [SMul X Y] : Prop where
  regular_smul : Regular (fun p : X × Y => p.1 • p.2)

export RegularMul (regular_mul)
export RegularAdd (regular_add)
export RegularInv (regular_inv)
export RegularNeg (regular_neg)
export RegularSMul (regular_smul)

@[to_additive (attr := fun_prop)] theorem Regular.mul [Mul Y] [RegularMul Y]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x * g x :=
  regular_mul.comp (hf.prodMk hg)

@[to_additive (attr := fun_prop)] theorem Regular.inv [Inv Y] [RegularInv Y]
    {f : X → Y} (hf : Regular f) :
    Regular fun x => (f x)⁻¹ :=
  regular_inv.comp hf

@[to_additive (attr := fun_prop)] theorem Regular.div [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x / g x :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

@[fun_prop] theorem Regular.smul [SMul Y Z] [RegularSMul Y Z]
    {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular fun x => f x • g x :=
  regular_smul.comp (hf.prodMk hg)

@[to_additive (attr := fun_prop)] theorem Regular.pow [Monoid Y] [RegularMul Y]
    {f : X → Y} (hf : Regular f) (n : ℕ) :
    Regular fun x => (f x)^n := by
  induction n with
  | zero => simpa only [pow_zero] using (regular_const (X := X) (y := (1 : Y)))
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

@[to_additive (attr := fun_prop)] theorem Regular.zpow [DivInvMonoid Y]
    [RegularMul Y] [RegularInv Y] {f : X → Y}
    (hf : Regular f) (n : ℤ) :
    Regular fun x => (f x)^n := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow n
  | negSucc n => simpa only [zpow_negSucc] using (hf.pow (n+1)).inv

@[to_additive (attr := fun_prop)] theorem regular_finsetProd
    [CommMonoid Y] [RegularMul Y] {ι : Type*} (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Regular (f i)) :
    Regular fun x => ∏ i ∈ s, f i x := by
  have h := Finset.prod_induction f Regular (fun _ _ => Regular.mul) regular_const hf
  exact h.congr fun _ => Finset.prod_apply _ _ _

instance : RegularMul ℂ where
  regular_mul := regular_iff.mpr <| (coords (ℂ × ℂ)).mul_mem
    regular_fst.mem_coords regular_snd.mem_coords

instance : RegularSMul ℂ ℂ where
  regular_smul := regular_mul

instance : RegularAdd ℂ where
  regular_add := regular_iff.mpr <| (coords (ℂ × ℂ)).add_mem
    regular_fst.mem_coords regular_snd.mem_coords

instance : RegularNeg ℂ where
  regular_neg := regular_iff.mpr <| (coords ℂ).neg_mem regular_id.mem_coords

@[to_additive]
instance [Mul X] [Mul Y] [RegularMul X] [RegularMul Y] : RegularMul (X × Y) where
  regular_mul := (regular_fst.fst.mul regular_snd.fst).prodMk
    (regular_fst.snd.mul regular_snd.snd)

@[to_additive]
instance [Inv X] [Inv Y] [RegularInv X] [RegularInv Y] : RegularInv (X × Y) where
  regular_inv := regular_fst.inv.prodMk regular_snd.inv

instance [SMul X Y] [SMul X Z] [RegularSMul X Y] [RegularSMul X Z] :
    RegularSMul X (Y × Z) where
  regular_smul := (regular_fst.smul regular_snd.fst).prodMk
    (regular_fst.smul regular_snd.snd)

section Pi
variable {ι : Type} {A : ι → Type} [∀ i, Preaffine (A i)]

@[to_additive]
instance [∀ i, Mul (A i)] [∀ i, RegularMul (A i)] : RegularMul (∀ i, A i) where
  regular_mul := regular_pi fun i => (regular_fst.apply i).mul (regular_snd.apply i)

@[to_additive]
instance [∀ i, Inv (A i)] [∀ i, RegularInv (A i)] : RegularInv (∀ i, A i) where
  regular_inv := regular_pi fun i => (regular_apply i).inv

instance [∀ i, SMul X (A i)] [∀ i, RegularSMul X (A i)] :
    RegularSMul X (∀ i, A i) where
  regular_smul := regular_pi fun i => regular_fst.smul (regular_snd.apply i)

end Pi

instance [Monoid X] : RegularInv Xˣ where
  regular_inv := regular_units_iff.mpr
    ⟨regular_units_inv, by simpa only [inv_inv] using (regular_units_val (Y := X))⟩

instance [Monoid X] [RegularMul X] : RegularMul Xˣ where
  regular_mul := regular_units_iff.mpr
    ⟨regular_fst.units_val.mul regular_snd.units_val,
      by simp only [_root_.mul_inv_rev, Units.val_mul]; fun_prop⟩

instance [Monoid X] [SMul X Y] [RegularSMul X Y] : RegularSMul Xˣ Y where
  regular_smul := regular_fst.units_val.smul regular_snd

/-! ## More operations -/

@[fun_prop] theorem Regular.if {p : Prop} [Decidable p]
    {f g : X → Y} (hf : Regular f) (hg : Regular g) :
    Regular fun x => if p then f x else g x := by
  split <;> assumption

@[fun_prop] theorem Regular.sumElim {ι κ : Type} {f : X → ι → Y} {g : X → κ → Y}
    (hf : Regular f) (hg : Regular g) :
    Regular fun x => Sum.elim (f x) (g x) :=
  regular_pi <| by
    rintro (i|j)
    · exact hf.apply i
    · exact hg.apply j

/-! ## Matrices -/

variable {l m n o : Type}

/-- Entrywise test for regularity into matrix space. -/
theorem regular_matrix_iff {A : X → Matrix m n Y} :
    Regular A ↔ ∀ i j, Regular fun x => A x i j :=
  show Regular (fun x i j => A x i j) ↔ _ by simp only [regular_pi_iff]

theorem regular_matrix {A : X → Matrix m n Y}
    (h : ∀ i j, Regular fun x => A x i j) : Regular A :=
  regular_matrix_iff.mpr h

theorem Regular.matrix_apply {A : X → Matrix m n Y} (h : Regular A)
    (i : m) (j : n) : Regular fun x => A x i j :=
  regular_matrix_iff.mp h i j

@[fun_prop] theorem Regular.matrix_of {A : X → m → n → Y} (h : Regular A) :
    Regular fun x => Matrix.of (A x) :=
  h

instance [Add X] [RegularAdd X] : RegularAdd (Matrix m n X) :=
  inferInstanceAs (RegularAdd (m → n → X))

instance [Neg X] [RegularNeg X] : RegularNeg (Matrix m n X) :=
  inferInstanceAs (RegularNeg (m → n → X))

instance [SMul X Y] [RegularSMul X Y] : RegularSMul X (Matrix m n Y) :=
  inferInstanceAs (RegularSMul X (m → n → Y))

@[fun_prop] theorem Regular.matrix_transpose {A : X → Matrix m n Y}
    (h : Regular A) : Regular fun x => (A x)ᵀ :=
  regular_matrix fun i j => h.matrix_apply j i

@[fun_prop] theorem Regular.matrix_submatrix {A : X → Matrix m n Y}
    (h : Regular A) (f : l → m) (g : o → n) :
    Regular fun x => (A x).submatrix f g :=
  regular_matrix fun i j => h.matrix_apply (f i) (g j)

@[fun_prop] theorem Regular.matrix_reindex {A : X → Matrix m n Y}
    (h : Regular A) (f : m ≃ l) (g : n ≃ o) :
    Regular fun x => (A x).reindex f g :=
  h.matrix_submatrix _ _

@[fun_prop] theorem Regular.matrix_diagonal [DecidableEq n] [Zero Y]
    {d : X → n → Y} (hd : Regular d) :
    Regular fun x => Matrix.diagonal (d x) :=
  regular_matrix fun i j => by
    simp only [Matrix.diagonal_apply]
    exact (hd.apply i).if regular_const

@[fun_prop] theorem Regular.matrix_updateRow [DecidableEq m] {A : X → Matrix m n Y}
    {d : X → n → Y} (h : Regular A) (i : m) (hd : Regular d) :
    Regular fun x => (A x).updateRow i (d x) :=
  regular_matrix fun r c => by
    simp only [Matrix.updateRow_apply]
    exact (hd.apply c).if (h.matrix_apply r c)

@[fun_prop] theorem Regular.matrix_fromBlocks {A : X → Matrix l n Y} {B : X → Matrix l o Y}
    {C : X → Matrix m n Y} {D : X → Matrix m o Y}
    (hA : Regular A) (hB : Regular B) (hC : Regular C) (hD : Regular D) :
    Regular fun x => Matrix.fromBlocks (A x) (B x) (C x) (D x) :=
  regular_matrix <| by
    rintro (i|i) (j|j)
    · exact hA.matrix_apply i j
    · exact hB.matrix_apply i j
    · exact hC.matrix_apply i j
    · exact hD.matrix_apply i j

@[fun_prop] theorem Regular.matrix_kronecker [Mul Y] [RegularMul Y]
    {A : X → Matrix m n Y} {B : X → Matrix l o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => Matrix.kronecker (A x) (B x) :=
  regular_matrix fun i j => (hA.matrix_apply i.1 j.1).mul (hB.matrix_apply i.2 j.2)

@[fun_prop] theorem Regular.matrix_trace [Fintype n] [AddCommMonoid Y] [RegularAdd Y]
    {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).trace := by
  change Regular fun x => ∑ i, A x i i
  exact regular_finsetSum _ fun i _ => h.matrix_apply i i

@[fun_prop] theorem Regular.matrix_mul [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {A : X → Matrix m n Y} {B : X → Matrix n o Y}
    (hA : Regular A) (hB : Regular B) :
    Regular fun x => A x * B x := by
  apply regular_matrix
  intro i j
  simp only [Matrix.mul_apply]
  exact regular_finsetSum _ fun k _ => (hA.matrix_apply i k).mul (hB.matrix_apply k j)

instance [Fintype n] [Mul X] [AddCommMonoid X] [RegularMul X] [RegularAdd X] :
    RegularMul (Matrix n n X) where
  regular_mul := regular_fst.matrix_mul regular_snd

@[fun_prop] theorem Regular.dotProduct [Fintype n] [Mul Y] [AddCommMonoid Y]
    [RegularMul Y] [RegularAdd Y] {a b : X → n → Y}
    (ha : Regular a) (hb : Regular b) :
    Regular fun x => a x ⬝ᵥ b x := by
  unfold _root_.dotProduct
  exact regular_finsetSum _ fun i _ => (ha.apply i).mul (hb.apply i)

@[fun_prop] theorem Regular.matrix_mulVec [Fintype n] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {A : X → Matrix m n Y} {v : X → n → Y} (hA : Regular A) (hv : Regular v) :
    Regular fun x => A x *ᵥ v x :=
  regular_pi fun i => (regular_pi fun j => hA.matrix_apply i j).dotProduct hv

@[fun_prop] theorem Regular.matrix_vecMul [Fintype m] [NonUnitalNonAssocSemiring Y]
    [RegularMul Y] [RegularAdd Y]
    {v : X → m → Y} {A : X → Matrix m n Y} (hv : Regular v) (hA : Regular A) :
    Regular fun x => v x ᵥ* A x :=
  regular_pi fun j => hv.dotProduct (regular_pi fun i => hA.matrix_apply i j)

instance [Fintype n] [DecidableEq n] [Semiring X] [RegularMul X] [RegularAdd X] :
    RegularSMul (Matrix n n X) (n → X) where
  regular_smul := regular_fst.matrix_mulVec regular_snd

section Determinant

variable [Fintype n] [DecidableEq n] [CommRing Y] [RegularMul Y] [RegularAdd Y]

@[fun_prop] theorem Regular.matrix_det {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact regular_finsetSum _ fun σ _ =>
    regular_const.mul (regular_finsetProd _ fun i _ => h.matrix_apply (σ i) i)

@[fun_prop] theorem Regular.matrix_adjugate {A : X → Matrix n n Y} (h : Regular A) :
    Regular fun x => (A x).adjugate :=
  regular_matrix fun i j => by
    simp only [Matrix.adjugate_apply]
    exact (h.matrix_updateRow j regular_const).matrix_det

@[fun_prop] theorem Regular.gl_det {A : X → GL n Y} (h : Regular A) :
    Regular fun x => GeneralLinearGroup.det (A x) := by
  refine regular_units_iff.mpr ⟨h.units_val.matrix_det, ?_⟩
  simp only [← map_inv]
  exact h.inv.units_val.matrix_det

end Determinant

/-! ## Evaluation `fun_prop` rules for function-valued coercions -/

@[fun_prop] theorem Regular.gl_row [Fintype n] [DecidableEq n] [Semiring Y]
    {A : X → GL n Y} (h : Regular A) (i : n) :
    Regular fun x => A x i :=
  regular_pi fun j => h.units_val.matrix_apply i j

@[fun_prop] theorem Regular.subtype_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    {p : (∀ i, A i) → Prop} {f : X → Subtype p} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.subtype_val.apply i

@[fun_prop] theorem Regular.subtype_matrix_row {p : Matrix m n Y → Prop}
    {f : X → Subtype p} (hf : Regular f) (i : m) :
    Regular fun x => (f x).val i :=
  regular_pi fun j => hf.subtype_val.matrix_apply i j

@[fun_prop] theorem Regular.units_pi_apply {A : n → Type} [∀ i, Preaffine (A i)]
    [Monoid (∀ i, A i)] {f : X → (∀ i, A i)ˣ} (hf : Regular f) (i : n) :
    Regular fun x => (f x).val i :=
  hf.units_val.apply i

@[fun_prop] theorem regular_coord' (f : coords X) : Regular fun x => f.val x := regular_coord f

/-! ## Polynomials -/

section

variable [CommSemiring Y] [RegularAdd Y] [RegularMul Y]
    {R : Type*} [CommSemiring R] [Algebra R Y]

@[fun_prop] theorem Regular.aeval {f : X → Y} (hf : Regular f) (p : Polynomial R) :
    Regular fun x => Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C r => simpa only [Polynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | monomial n r _ =>
    simpa only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X] using
      (regular_const (y := algebraMap R Y r)).mul (hf.pow (n+1))

@[fun_prop] theorem Regular.mv_aeval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n R) : Regular fun x => MvPolynomial.aeval (f x) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.aeval_C] using regular_const
  | add _ _ hp hq => simpa only [map_add] using hp.add hq
  | mul_X _ i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hf.apply i)

@[fun_prop] theorem Regular.mv_eval {f : X → n → Y} (hf : Regular f)
    (p : MvPolynomial n Y) : Regular fun x => MvPolynomial.eval (f x) p :=
  hf.mv_aeval p

@[fun_prop] theorem Regular.poly_eval {f : X → Y} (hf : Regular f)
    (p : Polynomial Y) : Regular fun x => Polynomial.eval (f x) p :=
  hf.aeval p

end

end OAI.NumberTheory.Transcendence.Groups
