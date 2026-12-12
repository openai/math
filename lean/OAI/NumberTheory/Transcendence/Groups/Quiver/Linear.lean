module

public import OAI.NumberTheory.Transcendence.Groups.Quiver.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
import OAI.NumberTheory.Transcendence.Geo.Gauge.Basis

/-! # Basis-free interface for tensor quiver local spanning -/

@[expose] public section
noncomputable section

open Module Function
open scoped TensorProduct Kronecker

namespace OAI.NumberTheory.Transcendence.Groups

universe u

variable {V : Type u} (M : V → Type*) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]

structure LinTensorQuiver where
  arr (v w : V) : (M v →ₗ[ℂ] M w) → Prop
  unit : V
  prod : V → V → V
  cross (v w : V) : M v →ₗ[ℂ] M w →ₗ[ℂ] M (prod v w)

namespace LinTensorQuiver

abbrev Ops := ∀ v, M v →ₗ[ℂ] M v

variable {M} (Q : LinTensorQuiver M)

def IsOp (g : Ops M) : Prop :=
  ∀ v w f, Q.arr v w f → ∀ x, g w (f x) = f (g v x)

structure IsTensor (g : Ops M) : Prop where
  op : Q.IsOp g
  unit : ∀ x, g Q.unit x = x
  cross (v w : V) (x y) : g (Q.prod v w) (Q.cross v w x y) =
    Q.cross v w (g v x) (g w y)

def Hom (v w : V) (f : M v →ₗ[ℂ] M w) : Prop :=
  ∀ g, Q.IsOp g → ∀ x, g w (f x) = f (g v x)

abbrev incl (v w : V) := TensorProduct.lift (Q.cross v w)

structure Good : Prop where
  unit_dim : finrank ℂ (M Q.unit) = 1
  unit (v : V) (x : M Q.unit) : Q.Hom v _ (Q.cross Q.unit v x)
  injective (v w : V) : Injective (Q.incl v w)
  stable (v w : V) (g : Ops M) : Q.IsOp g →
    ∀ x y, g (Q.prod v w) (Q.cross v w x y) ∈ (Q.incl v w).range
  natural (u v w : V) (a) : Q.arr v w a →
    ∃ f, Q.Hom (Q.prod u v) (Q.prod u w) f ∧
      ∀ x y, f (Q.cross u v x y) = Q.cross u w x (a y)
  symm (v w : V) : ∃ f, Q.Hom (Q.prod v w) (Q.prod w v) f ∧
    ∀ x y, f (Q.cross v w x y) = Q.cross w v y x
  assoc (u v w : V) : ∃ f,
    Q.Hom (Q.prod u (Q.prod v w)) (Q.prod (Q.prod u v) w) f ∧
    ∀ x y z, f (Q.cross u _ x (Q.cross v w y z)) =
      Q.cross _ w (Q.cross u v x y) z
  countable : ∃ s : Set V, s.Countable ∧ ∀ v, ∃ w ∈ s, ∃ f, Q.Hom v w f ∧ Injective f
  nondegenerate (g : Ops M) : Q.IsTensor g → ∀ v, Bijective (g v)

section matrix

open LinearMap Matrix

variable [∀ v, FiniteDimensional ℂ (M v)]

local notation "B" v:max => Module.finBasis ℂ (M v)

abbrev matrix : TensorQuiver V where
  d v := ⟨Fin (finrank ℂ (M v))⟩
  arr v w f := ∃ a, Q.arr v w a ∧ toMatrix (B v) (B w) a = f
  unit := Q.unit
  prod := Q.prod
  incl v w := toMatrix ((B v).tensorProduct (B w)) (B (Q.prod v w)) (Q.incl v w)

abbrev asMatrix : Ops M ≃ₗ[ℂ] Q.matrix.Family :=
  LinearEquiv.piCongrRight fun v => toMatrix (B v) (B v)

lemma asMatrix_op (g : Ops M) :
    Q.matrix.IsOp (Q.asMatrix g) ↔ Q.IsOp g := by
  constructor
  · intro h v w f hf
    exact (toMatrix_square_iff (B v) (B w) (B v) (B w) f (g w) (g v) f).mp
      (h.comm v w _ ⟨f,hf,rfl⟩)
  · intro h
    constructor
    rintro v w _ ⟨f,hf,rfl⟩
    exact (toMatrix_square_iff (B v) (B w) (B v) (B w) f (g w) (g v) f).mpr
      (h v w f hf)

lemma intertwines {v w f} (hf : Q.Hom v w f) :
    Q.matrix.Intertwines v w (toMatrix (B v) (B w) f) := by
  intro g hg
  obtain ⟨g,rfl⟩ := Q.asMatrix.surjective g
  exact (toMatrix_square_iff (B v) (B w) (B v) (B w) f (g w) (g v) f).mpr
    (hf g ((Q.asMatrix_op g).mp hg))

lemma tensor_of_matrix {g : Ops M} (h : Q.matrix.IsTensor (Q.asMatrix g)) :
    Q.IsTensor g where
  op := (Q.asMatrix_op g).mp h.toIsOp
  unit x := by
    have e : g Q.unit = LinearMap.id :=
      (toMatrix (B Q.unit) (B Q.unit)).injective
        ((show toMatrix (B Q.unit) (B Q.unit) (g Q.unit) = 1 from h.unit).trans
          (toMatrix_id _).symm)
    rw [e]; rfl
  cross v w x y := by
    let b := (B v).tensorProduct (B w)
    have e := (toMatrix_square_iff b (B (Q.prod v w)) b (B (Q.prod v w))
      (Q.incl v w) (g (Q.prod v w)) (TensorProduct.map (g v) (g w)) (Q.incl v w)).mp
      (by unfold b; rw [TensorProduct.toMatrix_map]; exact h.prod v w) (x ⊗ₜ[ℂ] y)
    simpa [incl] using e

variable {Q}

lemma Good.countablyCovered (h : Q.Good) :
    Q.matrix.CountablyCovered := by
  obtain ⟨s,hs,he⟩ := h.countable
  refine ⟨s,hs,fun v => ?_⟩
  obtain ⟨w,hw,f,hf,hi⟩ := he v
  exact ⟨w,hw,_, Q.intertwines hf, (injective_toMatrix_mulVec _ _ _).mpr hi⟩

lemma Good.matrix_nondegenerate (h : Q.Good) :
    Q.matrix.Nondegenerate := by
  intro g hg v
  obtain ⟨g,rfl⟩ := Q.asMatrix.surjective g
  let e := LinearEquiv.ofBijective (g v) (h.nondegenerate g (Q.tensor_of_matrix hg) v)
  exact ⟨LinearEquiv.toGL (B v) (B v) e, rfl⟩

lemma matrix_right (u v w : V) :
    Q.matrix.right u v w =
      toMatrix ((B u).tensorProduct ((B v).tensorProduct (B w))) (B _)
        (Q.incl u (Q.prod v w) ∘ₗ TensorProduct.map LinearMap.id (Q.incl v w)) := by
  rw [toMatrix_comp _ ((B u).tensorProduct (B (Q.prod v w))) _,
    TensorProduct.toMatrix_map, toMatrix_id]
  rfl

lemma matrix_left (u v w : V) :
    Q.matrix.left u v w =
      (toMatrix (((B u).tensorProduct (B v)).tensorProduct (B w)) (B _)
        (Q.incl (Q.prod u v) w ∘ₗ TensorProduct.map (Q.incl u v) LinearMap.id)).submatrix
          _root_.id (Equiv.prodAssoc _ _ _).symm := by
  rw [toMatrix_comp _ ((B (Q.prod u v)).tensorProduct (B w)) _,
    TensorProduct.toMatrix_map, toMatrix_id]
  rfl

lemma incl_mat (v w : V) : Q.matrix.incl v w =
    toMatrix ((B v).tensorProduct (B w)) (B (Q.prod v w)) (Q.incl v w) := rfl

lemma Good.coherent (h : Q.Good) : Q.matrix.Coherent where
  unit_unique := by
    change Nonempty (Unique (Fin (finrank ℂ (M Q.unit))))
    rw [h.unit_dim]
    exact ⟨inferInstance⟩
  unit v e := by
    have w : (Q.matrix.incl Q.unit v).submatrix _root_.id (e, ·) =
        toMatrix (B v) (B _) (Q.cross Q.unit v ((B Q.unit) e)) := by
      ext i j; simp [toMatrix_apply, incl]
    exact w.symm ▸ Q.intertwines (h.unit v ((B Q.unit) e))
  injective v w := (injective_toMatrix_mulVec _ _ _).mpr (h.injective v w)
  stable v w g hg := by
    obtain ⟨g,rfl⟩ := Q.asMatrix.surjective g
    let a := g (Q.prod v w) ∘ₗ Q.incl v w
    have ha : ∀ z, a z ∈ (Q.incl v w).range := by
      intro z
      induction z with
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
      | tmul x y =>
        simpa [a,incl] using h.stable v w g ((Q.asMatrix_op g).mp hg) x y
    obtain ⟨b,hb⟩ := Module.projective_lifting_property
      (Q.incl v w).rangeRestrict (a.codRestrict _ ha)
      (range_eq_top.mp (Q.incl v w).range_rangeRestrict)

    let c := (B v).tensorProduct (B w)
    let d := (B (Q.prod v w))
    exact ⟨toMatrix c c b, (toMatrix_square_iff c d c d
      (Q.incl v w) (g (Q.prod v w)) b (Q.incl v w)).mpr fun z =>
      congrArg Subtype.val (LinearMap.congr_fun hb.symm z)⟩
  natural u v w a ha := by
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨f,hf,e⟩ := h.natural u v w a ha
    refine ⟨_, Q.intertwines hf, ?_⟩
    have t := (toMatrix_square_iff ((B u).tensorProduct (B v)) (B (Q.prod u v))
      ((B u).tensorProduct (B w)) (B (Q.prod u w))
      (Q.incl u v) f (TensorProduct.map LinearMap.id a) (Q.incl u w)).mpr
      (by intro z; induction z <;> simp_all [incl])
    rw [TensorProduct.toMatrix_map, toMatrix_id] at t
    exact t
  symmetry v w := by
    obtain ⟨f,hf,e⟩ := h.symm v w
    refine ⟨_, Q.intertwines hf, ?_⟩
    rw [incl_mat, incl_mat, ← toMatrix_comp]
    ext i ⟨j,k⟩
    simp [toMatrix_apply, incl, e]
  assoc u v w := by
    obtain ⟨f,hf,e⟩ := h.assoc u v w
    refine ⟨_, Q.intertwines hf, ?_⟩
    rw [matrix_right, matrix_left, ← toMatrix_comp]
    ext i ⟨j,k,l⟩
    simp [toMatrix_apply, incl, e]


variable [TensorQuiver.LocalSpan.{u}]

theorem Good.test (h : Q.Good)
    {ι : Type} [Finite ι] (v : ι → V)
    (P : (∀ i, M (v i) →ₗ[ℂ] M (v i)) → Prop)
    (zero : P 0)
    (tensor : ∀ g, Q.IsTensor g → P (fun i => g (v i)))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : ℂ) x, P x → P (c • x))
    (g : Ops M) (hg : Q.IsOp g) :
    P (fun i => g (v i)) := by
  let e : (∀ i, M (v i) →ₗ[ℂ] M (v i)) ≃ₗ[ℂ]
      ∀ i, Matrix (Q.matrix.d (v i)) (Q.matrix.d (v i)) ℂ :=
    LinearEquiv.piCongrRight fun i => toMatrix (B (v i)) (B (v i))
  rw [← e.symm_apply_apply (fun i => g (v i))]
  refine Q.matrix.test_linear h.coherent h.countablyCovered h.matrix_nondegenerate
    v (fun x => P (e.symm x)) ?_ ?_ ?_ ?_ (Q.asMatrix g) ((Q.asMatrix_op g).mpr hg)
  · rw [map_zero]; exact zero
  · intro f hf
    apply tensor (Q.asMatrix.symm fun i => (f i).val)
    apply Q.tensor_of_matrix
    rw [LinearEquiv.apply_symm_apply]; exact hf
  · intro x y hx hy; rw [map_add]; exact add _ _ hx hy
  · intro c x hx; rw [map_smul]; exact smul _ _ hx

end matrix
end LinTensorQuiver
end OAI.NumberTheory.Transcendence.Groups
