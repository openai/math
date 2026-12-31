module

public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Maps on completions
-/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.Place

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Field M] [NumberField M]

section

variable (v : Place K) {R : Type} [NormedField R] [CompleteSpace R] (f : K →+* R)
  (hf : ∀ x, ‖f x‖ = v.abv x)

include hf in
private theorem exists_extend :
    ∃ F : v.Comp →+* R, Isometry F ∧ ∀ x, F (algebraMap K _ x) = f x :=
  exists_extend_isometry _ _ v.denseRange
    (fun x => by rw [hf, v.norm_algebraMap])

/-- Extend to the completion. -/
def extend (hf : ∀ x, ‖f x‖ = v.abv x) : v.Comp →+* R :=
  (exists_extend v f hf).choose

theorem isometry_extend : Isometry (v.extend f hf) :=
  (exists_extend v f hf).choose_spec.1

@[simp] theorem extend_algebraMap (x : K) :
    v.extend f hf (algebraMap K _ x) = f x :=
  (exists_extend v f hf).choose_spec.2 x

end

theorem comp_ext (v : Place K) {α : Type*} [TopologicalSpace α] [T2Space α]
    {f g : v.Comp → α} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f (algebraMap K _ x) = g (algebraMap K _ x))
    (x : v.Comp) : f x = g x :=
  v.denseRange.induction_on x (isClosed_eq hf hg) h

variable {v : Place K} {w : Place L} (f : K →+* L) (h : w.restrict f = v)

/-- Map on completions induced by a map of number fields. -/
def map (h : w.restrict f = v) : v.Comp →+* w.Comp :=
  v.extend ((algebraMap L w.Comp).comp f) (fun x => by
    rw [RingHom.comp_apply, norm_algebraMap, ← h, abv_restrict])

theorem isometry_map : Isometry (map f h) := isometry_extend _ _ _

theorem continuous_map : Continuous (map f h) := (isometry_map f h).continuous

@[simp] theorem norm_map (x : v.Comp) : ‖map f h x‖ = ‖x‖ :=
  (isometry_map f h).norm_map_of_map_zero (map_zero _) x

@[simp] theorem map_algebraMap (x : K) :
    map f h (algebraMap K _ x) = algebraMap L _ (f x) :=
  extend_algebraMap ..

theorem map_mem_ring (x : v.Comp) :
    map f h x ∈ w.ring ↔ x ∈ v.ring := by
  subst v
  cases w with
  | infinite w => exact ⟨fun _ => trivial, fun _ => trivial⟩
  | finite w =>
    change _ ↔ ‖x‖ ≤ 1
    rw [mem_finite_ring, norm_map]

@[simp] theorem map_id (v : Place K) :
    map (RingHom.id K) v.restrict_id = RingHom.id _ := by
  ext x
  exact v.comp_ext (continuous_map ..) continuous_id (map_algebraMap _ _) x

theorem map_comp {z : Place M} (g : L →+* M) (h' : z.restrict g = w) :
    map (v := v) (w := z) (g.comp f) (by rw [restrict_comp, h', h]) =
      (map g h').comp (map f h) := by
  ext x
  refine v.comp_ext (continuous_map ..)
    ((continuous_map g h').comp (continuous_map f h)) ?_ x
  simp only [Function.comp_apply, map_algebraMap, RingHom.comp_apply, implies_true]

/-- Equivalence of completions induced by an isomorphism of number fields. -/
@[expose] def congr (e : K ≃+* L) (he : w.restrict e = v) : v.Comp ≃+* w.Comp :=
  let h' : v.restrict e.symm = w := by
    rw [← he, ← restrict_comp, RingEquiv.comp_symm, restrict_id]
  { map e.toRingHom he with
    invFun := map e.symm.toRingHom h'
    left_inv := by
      intro x
      exact v.comp_ext
        ((continuous_map _ h').comp (continuous_map _ he))
        continuous_id (by simp) x
    right_inv := by
      intro x
      exact w.comp_ext
        ((continuous_map _ he).comp (continuous_map _ h'))
        continuous_id (by simp) x }

theorem congr_apply (e : K ≃+* L) (he : w.restrict e = v) (x : v.Comp) :
    congr e he x = map e.toRingHom he x := rfl

@[expose] section

variable (v w) [Algebra K L] [h : Fact (w.restrict (algebraMap K L) = v)]

namespace CompAlgebra

open Langlands

/-!
`open scoped OAI.NumberTheory.Langlands.Place.CompAlgebra` to get `Algebra v.Comp w.Comp` from
`Fact (w.restrict (algebraMap K L) = v)`.

**Warning:** Don't use with definitionally identical places (diamond).
-/

scoped instance : NormedAlgebra v.Comp w.Comp :=
  letI := (map _ h.out).toAlgebra
  haveI : NormSMulClass v.Comp w.Comp :=
    normSMulClass_of_norm_algebraMap (norm_map _ h.out)
  toNormedAlgebra _ _

scoped instance : IsScalarTower K v.Comp w.Comp :=
  .of_algebraMap_eq fun x => (map_algebraMap _ h.out x).symm

scoped instance (v : FinPlace K) (w : FinPlace L)
    [hh : Fact (w.restrict (algebraMap K L) = v)] :
    Fact (w.toPlace.restrict (algebraMap K L) = v.toPlace) :=
  ⟨congrArg finite hh.out⟩

scoped instance (v : InfinitePlace K) (w : InfinitePlace L)
    [hh : Fact (w.comap (algebraMap K L) = v)] :
    Fact (w.toPlace.restrict (algebraMap K L) = v.toPlace) :=
  ⟨congrArg infinite hh.out⟩

end CompAlgebra

open scoped CompAlgebra in
theorem algebraMap_comp :
    algebraMap v.Comp w.Comp = map _ h.out := rfl

end

end OAI.NumberTheory.Langlands.Place
