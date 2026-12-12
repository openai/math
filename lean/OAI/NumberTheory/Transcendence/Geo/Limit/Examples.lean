module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section FG

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
variable {I : Type u} [Preorder I] (s : I → Subalgebra R A) (hs : Monotone s)

@[implicit_reducible]
def subalgebrasStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def subalgebras : RingTower (WithTop I) :=
  (subalgebrasStages s hs).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

lemma good_subalgebras (h : ∀ x : A, ∃ i, x ∈ s i) : (subalgebras s hs).Good := by
  unfold subalgebras
  apply good_withTop
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(⟨x,hi⟩ : s i),rfl⟩
  · intro i a b e
    have : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [this]⟩

variable (R A)

@[implicit_reducible]
def fg : RingTower (WithTop (Finset A)) :=
  subalgebras (fun i => Algebra.adjoin R (i : Set A)) (fun _ _ h => Algebra.adjoin_mono h)

@[simp] lemma fg_obj_top : (fg R A).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma fg_obj_coe (i : Finset A) :
    (fg R A).obj ↑i = CommRingCat.of (Algebra.adjoin R (i : Set A)) := rfl

@[simp] lemma fg_map_top (i : Finset A) :
    (fg R A).map (i := ↑i) le_top =
      CommRingCat.ofHom (Algebra.adjoin R (i : Set A)).val.toRingHom := rfl

@[simp] lemma fg_map_coe {i j : Finset A} (h : (i : WithTop (Finset A)) ≤ ↑j) :
    (fg R A).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (Algebra.adjoin_mono (R := R)
        (show (i : Set A) ⊆ (j : Set A) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

lemma finiteType_fg (i : Finset A) :
    Algebra.FiniteType R (Algebra.adjoin R (i : Set A)) :=
  Algebra.FiniteType.adjoin_of_finite i.finite_toSet

instance : (fg R A).Good :=
  good_subalgebras _ _ (fun x => ⟨{x}, Algebra.subset_adjoin (by simp)⟩)

end FG

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

@[implicit_reducible]
def intermediateFieldsStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (IntermediateField.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def intermediateFields : RingTower (WithTop I) :=
  (intermediateFieldsStages s hs).withTop (A := CommRingCat.of L)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

lemma good_intermediateFields (h : ∀ x : L, ∃ i, x ∈ s i) : (intermediateFields s hs).Good := by
  unfold intermediateFields
  apply good_withTop
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(⟨x,hi⟩ : s i),rfl⟩
  · intro i a b e
    have : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [this]⟩

variable (K L)

@[implicit_reducible]
def alg : RingTower (WithTop (Finset L)) :=
  intermediateFields (fun i => IntermediateField.adjoin K (i : Set L)) (fun _ _ h => IntermediateField.adjoin.mono K _ _ h)

@[simp] lemma alg_obj_top : (alg K L).obj ⊤ = CommRingCat.of L := rfl

@[simp] lemma alg_obj_coe (i : Finset L) :
    (alg K L).obj ↑i = CommRingCat.of (IntermediateField.adjoin K (i : Set L)) := rfl

@[simp] lemma alg_map_top (i : Finset L) :
    (alg K L).map (i := ↑i) le_top =
      CommRingCat.ofHom (IntermediateField.adjoin K (i : Set L)).val.toRingHom := rfl

@[simp] lemma alg_map_coe {i j : Finset L} (h : (i : WithTop (Finset L)) ≤ ↑j) :
    (alg K L).map h =
      CommRingCat.ofHom (IntermediateField.inclusion (IntermediateField.adjoin.mono K _ _
        (show (i : Set L) ⊆ (j : Set L) from (WithTop.coe_le_coe.mp h : i ≤ j)))).toRingHom := rfl

lemma finite_alg [Algebra.IsAlgebraic K L] (i : Finset L) :
    FiniteDimensional K (IntermediateField.adjoin K (i : Set L)) :=
  IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

instance : (alg K L).Good :=
  good_intermediateFields _ _ (fun x => ⟨{x}, IntermediateField.subset_adjoin K _ (by simp)⟩)

end Alg

section Localization
open IsLocalization.Away

variable {R : Type*} [CommRing R]
variable {I : Type u} [Preorder I] (s : I → R)
  (hs : ∀ ⦃i j⦄, i ≤ j → s i ∣ s j)
  (B : I → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
  [∀ i, IsLocalization.Away (s i) (B i)]
  (A : Type u) [CommRing A] [Algebra R A]
  (hu : ∀ i, IsUnit (algebraMap R A (s i)))

omit [Preorder I] in
lemma isUnit_of_dvd_stage (t : R) {i : I} (h : t ∣ s i) :
    IsUnit (algebraMap R (B i) t) :=
  isUnit_of_dvd_unit (map_dvd _ h) (algebraMap_isUnit _)

@[implicit_reducible]
def localizeStages : RingTower I where
  obj i := CommRingCat.of (B i)
  map {i j} h := CommRingCat.ofHom (lift (s i) (isUnit_of_dvd_stage s B _ (hs h)))
  map_refl i := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
    ext x; simp
  map_comp {i j k} _ _ := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
    ext x; simp [lift_eq]

@[implicit_reducible]
def localizeAlong : RingTower (WithTop I) :=
  (localizeStages s hs B).withTop (A := CommRingCat.of A)
    (fun i => CommRingCat.ofHom (lift (s i) (hu i))) (by
      intro i j _
      apply CommRingCat.hom_ext
      let : Algebra R ((localizeStages s hs B).obj i) := inferInstanceAs (Algebra R (B i))
      let : IsLocalization.Away (s i) ((localizeStages s hs B).obj i) :=
        inferInstanceAs (IsLocalization.Away (s i) (B i))
      apply IsLocalization.ringHom_ext (Submonoid.powers (s i))
      ext x; simp [localizeStages, lift_eq])

@[simp] lemma localizeAlong_obj_top :
    (localizeAlong s hs B A hu).obj ⊤ = CommRingCat.of A := rfl

@[simp] lemma localizeAlong_obj_coe (i : I) :
    (localizeAlong s hs B A hu).obj ↑i = CommRingCat.of (B i) := rfl

@[simp] lemma localizeAlong_map_top (i : I) :
    (localizeAlong s hs B A hu).map (i := ↑i) le_top =
      CommRingCat.ofHom (lift (S := B i) (s i) (hu i)) := rfl

@[simp] lemma localizeAlong_map_coe {i j : I} (h : (i : WithTop I) ≤ ↑j) :
    (localizeAlong s hs B A hu).map h =
      CommRingCat.ofHom (lift (S := B i) (s i)
        (isUnit_of_dvd_stage s B _ (hs (WithTop.coe_le_coe.mp h)))) := rfl

lemma good_localizeAlong [IsDirectedOrder I] (S : Submonoid R) [IsLocalization S A]
    (h : ∀ t ∈ S, ∃ i, t ∣ s i) :
    (localizeAlong s hs B A hu).Good := by
  unfold localizeAlong
  apply good_withTop
  · intro x
    change A at x
    obtain ⟨⟨a,t⟩, he⟩ := IsLocalization.surj S x
    obtain ⟨i,hi⟩ := h _ t.property
    obtain ⟨b,hb⟩ := (isUnit_of_dvd_stage s B _ hi).dvd (a := algebraMap _ _ a)
    refine ⟨i,b,?_⟩
    change lift _ (hu i) b = x
    apply (IsLocalization.map_units A t).mul_left_inj.mp
    rw [he, ← lift_eq (S := B i) _ (hu i) a, hb, map_mul, lift_eq, mul_comm]

  · intro i a b e
    change B i at a b
    change lift (s i) (hu i) a = lift (s i) (hu i) b at e
    obtain ⟨n, y, hy⟩ := surj (s i) (a-b)
    have ey : algebraMap R A y = algebraMap R A 0 := by
      rw [← lift_eq (S := B i) (s i) (hu i) y, ← hy, map_mul, map_sub, e,
        sub_self, zero_mul, map_zero]
    obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists S A).mp ey
    obtain ⟨j,hj⟩ := h _ t.property
    obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
    refine ⟨k,hik, ?_⟩
    have ui := isUnit_of_dvd_stage s B _ (hs hik)
    have ut := isUnit_of_dvd_stage s B _ (hj.trans (hs hjk))
    change lift (s i) ui a = lift (s i) ui b
    rw [← sub_eq_zero, ← map_sub, ← (ui.pow n).mul_left_eq_zero,
      ← lift_eq (S := B i) (s i) ui (s i), ← map_pow, ← map_mul,
      hy, lift_eq, ← ut.mul_right_eq_zero, ← map_mul, ht, mul_zero, map_zero]

end Localization

section Denom

variable {R : Type u} [CommRing R] (S : Submonoid R)

/-- Elements of a submonoid, ordered by divisibility in the ambient ring. -/
structure Denom where
  val : R
  property : val ∈ S

instance : Preorder (Denom S) where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

instance : OrderBot (Denom S) where
  bot := ⟨1, S.one_mem⟩
  bot_le _ := one_dvd _

instance : IsDirectedOrder (Denom S) :=
  ⟨fun a b => ⟨⟨_, S.mul_mem a.property b.property⟩, dvd_mul_right .., dvd_mul_left ..⟩⟩

variable (A : Type u) [CommRing A] [Algebra R A] [IsLocalization S A]

/-- Localization as a colimit of principal localizations. -/
abbrev localize : RingTower (WithTop (Denom S)) :=
  localizeAlong Denom.val (fun _ _ => id) (fun i => Localization.Away i.val)
    A (fun i => IsLocalization.map_units A (⟨i.val, i.property⟩ : S))

instance : (localize S A).Good :=
  good_localizeAlong _ _ _ _ _ S (fun t ht => ⟨⟨t, ht⟩, dvd_refl _⟩)

end Denom

section Factorial

variable (R : Type) [CommRing R] (K : Type) [Field K] [CharZero K] [Algebra R K]

lemma factorial_unit (n : ℕ) : IsUnit (algebraMap R K (n.factorial : R)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The tower of principal localizations away from factorials. -/
abbrev factorial : RingTower (WithTop ℕ) :=
  localizeAlong (fun i => (i.factorial : R))
    (fun _ _ h => Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h))
    (fun i => Localization.Away (i.factorial : R)) K (factorial_unit R K)

instance [Algebra.IsAlgebraic ℤ R] [IsFractionRing R K] :
    (factorial R K).Good := by
  refine good_localizeAlong _ _ _ _ _ (nonZeroDivisors R) ?_
  intro t ht
  have ha : IsAlgebraic ℤ t := Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨m, hm, hd⟩ := ha.exists_nonzero_dvd ht
  refine ⟨m.natAbs, hd.trans ?_⟩
  rw [← map_natCast (algebraMap ℤ R)]
  exact map_dvd _ (Int.dvd_natAbs_self.trans
    (Nat.cast_dvd_cast (Nat.dvd_factorial (Int.natAbs_pos.mpr hm) le_rfl)))

end Factorial

end OAI.NumberTheory.Transcendence.Spread.RingTower
