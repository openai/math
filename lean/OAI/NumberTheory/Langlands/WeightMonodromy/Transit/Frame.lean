module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Torus
import OAI.NumberTheory.Langlands.WeightMonodromy.Transit.Range
import OAI.NumberTheory.Langlands.LAG.Char

/-!
# Diagonal frames for tori

A diagonal frame includes a torus element separating the different weights.
We study those elements of the ambient group which are block-diagonal and
whose centralizer consists only of block-diagonal elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Transit

set_option autoImplicit false

open Set Function Module Langlands LAG Langlands.WeightMonodromy Degree

variable {k G : Type} [Field k] [Group G] [Coord k G]

/-- A torus in diagonal coordinates, with a distinguishing element. -/
structure Frame (X : FRep k G) (T : Subgroup G) (ι : Type) where
  faithful : Injective X.ρ
  alg : X.Algebraic
  tor : Torus X T
  b : Basis ι k X
  w : ι → T → k
  diag : Diag X T.subtype b w
  t : T
  sep {i j : ι} : w i t = w j t → w i = w j

variable {X : FRep k G} {T : Subgroup G}

theorem frame_exists (hf : Injective X.ρ) (hx : X.Algebraic) (ht : Torus X T) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (Frame X T ι) := by
  obtain ⟨ι, b, w, d, -⟩ := ht.split
  have := Module.Finite.finite_basis b
  suffices ∃ t, ∀ i j, w i t = w j t → w i = w j by
    obtain ⟨t, h⟩ := this
    exact ⟨ι, Fintype.ofFinite _, ⟨hf, hx, ht, b, w, d, t, h _ _⟩⟩
  by_contra! hn
  let bad (p : {p : ι × ι // w p.1 ≠ w p.2}) := {t | w p.val.1 t = w p.val.2 t}
  have reg (i) := regular_weight hx (d.mem i)
  obtain ⟨p, hp⟩ := (zIrred_univ_subtype_iff.mpr ht.irred).subset_of_iUnion (a := bad)
    (fun p => zClosed_eq (reg _) (reg _))
    (fun t _ => by
      obtain ⟨i, j, e, h⟩ := hn t
      exact mem_iUnion.mpr ⟨⟨(i, j), h⟩, e⟩)
  exact p.property (funext fun t => hp (mem_univ t))

/-- Every element centralizing `z` (in particular `z` itself) centralizes `T`. -/
def Clean (T : Subgroup G) (z : G) : Prop :=
  ∀ y, Commute z y → ∀ a : T, Commute y (a : G)

namespace Frame

variable {ι : Type} (F : Frame X T ι)

/-- Weight as a character. -/
def wt (i : ι) : T →* k where
  toFun := F.w i
  map_one' := by
    apply smul_left_injective k (F.b.ne_zero i)
    beta_reduce
    rw [← F.diag, map_one, map_one, End.one_apply, one_smul]
  map_mul' a b := by
    apply smul_left_injective k (F.b.ne_zero i)
    beta_reduce
    rw [← F.diag, map_mul, map_mul, End.mul_apply, F.diag, map_smul, F.diag,
      smul_smul, mul_comm]

theorem w_ne (i : ι) (a : T) : F.w i a ≠ 0 :=
  ((Group.isUnit a).map (F.wt i)).ne_zero

theorem w_inv (i : ι) (a : T) : F.w i a⁻¹ = (F.w i a)⁻¹ := (F.wt i).map_inv a

def ratio (i j : ι) : T →* k where
  toFun a := F.wt i a / F.wt j a
  map_one' := by rw [map_one, map_one, div_one]
  map_mul' a b := by rw [map_mul, map_mul, div_mul_div_comm]

theorem ratio_eq (i j : ι) (a : T) : F.ratio i j a = F.w i a / F.w j a := rfl

theorem ratio_same {i j} (h : F.w i = F.w j) (a : T) : F.ratio i j a = 1 := by
  rw [ratio_eq, h, div_self (F.w_ne _ _)]

theorem ratio_sep {i j} (h : F.w i ≠ F.w j) : F.ratio i j F.t ≠ 1 := by
  rw [ratio_eq, Ne, div_eq_one_iff_eq (F.w_ne _ _)]
  exact fun e => h (F.sep e)

theorem ratio_surj [RegularGroup k G] [Affine k G] [IsAlgClosed k]
    {i j} (h : F.w i ≠ F.w j) {c : k} (hc : c ≠ 0) :
    ∃ a, F.ratio i j a = c := by
  have : Affine k T := F.tor.closed.affine
  refine char_surj (zIrred_univ_subtype_iff.mpr F.tor.irred) ?_ (F.ratio_sep h) hc
  have reg (i) := regular_weight F.alg (F.diag.mem i)
  exact ((reg i).mul ((reg j).comp' regular_id.inv)).congr fun a => by
    rw [w_inv, ratio_eq, div_eq_mul_inv]

variable [Fintype ι] [DecidableEq ι]

def mat : G →* Matrix ι ι k :=
  (LinearMap.toMatrixAlgEquiv F.b).toAlgHom.toMonoidHom.comp X.ρ

theorem mat_injective : Injective F.mat :=
  (LinearMap.toMatrix F.b F.b).injective.comp F.faithful

theorem regular_mat : Regular k F.mat := (regular_toMatrix F.b).comp F.alg.regular

theorem mat_diag (a : T) :
    F.mat a = Matrix.diagonal (fun i => F.w i a) := by
  ext i j
  change LinearMap.toMatrix F.b F.b (X.ρ (T.subtype a)) i j = _
  rw [LinearMap.toMatrix_apply, F.diag, map_smul, Finsupp.smul_apply,
    Basis.repr_self_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem mat_conj (a : T) (z : G) (i j) :
    F.mat ((a : G) * z * (a : G)⁻¹) i j = F.ratio i j a * F.mat z i j := by
  rw [map_mul, map_mul, mat_diag, ← Subgroup.coe_inv, F.mat_diag (a⁻¹), Matrix.mul_diagonal,
    Matrix.diagonal_mul, ratio_eq, w_inv, div_eq_mul_inv, mul_right_comm]

/-- Block diagonal. -/
def Block (z : G) : Prop := ∀ i j, F.w i ≠ F.w j → F.mat z i j = 0

theorem block_diag (a : T) : F.Block a := by
  intro i j hij
  rw [mat_diag, Matrix.diagonal_apply_ne _ (ne_of_apply_ne _ hij)]

theorem commute_block {z : G} (hz : F.Block z) (a : T) : Commute z (a : G) := by
  apply F.mat_injective
  rw [map_mul, map_mul, mat_diag]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : F.w i = F.w j
  · rw [h, mul_comm]
  · rw [hz i j h, zero_mul, mul_zero]

section
open scoped Classical
local notation "M" => Matrix ι ι k

private def keep : End k M where
  toFun Y := Matrix.of fun i j => if F.w i = F.w j then Y i j else 0
  map_add' x y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' r x := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

private def ad : End k X →ₗ[k] End k M :=
  (LinearMap.mul k M - (LinearMap.mul k M).flip).comp (LinearMap.toMatrix F.b F.b).toLinearMap

private def op (z : G) : End k M :=
  F.keep + F.ad (X.ρ z)

private theorem regular_op : Regular k F.op := by
  apply regular_linear_iff.mpr
  intro p
  simp only [op, map_add]
  exact regular_const.add ((regular_dual (p.comp F.ad)).comp F.alg.regular)

private theorem det_iff (z : G) :
    LinearMap.det (F.op z) ≠ 0 ↔ Injective (F.op z) := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff, LinearMap.ker_eq_bot]

private theorem inj_t : Injective (F.op F.t) := by
  refine (injective_iff_map_eq_zero _).mpr fun Y h => ?_
  ext i j
  have h' := congrArg (fun Z => Z i j) h
  change (if F.w i = F.w j then Y i j else 0) +
    ((F.mat F.t * Y) i j - (Y * F.mat F.t) i j) = 0 at h'
  rw [mat_diag, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (Y i j), ← sub_mul] at h'
  split at h'
  next he =>
    rw [he, sub_self, zero_mul, add_zero] at h'
    exact h'
  next he =>
    rw [zero_add, mul_eq_zero] at h'
    exact h'.resolve_left (fun h => he (F.sep (sub_eq_zero.mp h)))

/-- Near `t`, block diagonal elements are clean. Use determinant on matrices
of `blockProjection + ad(z)`. -/
theorem clean_open :
    ∃ q : G → k, Regular k q ∧ q F.t ≠ 0 ∧ ∀ z, F.Block z → q z ≠ 0 → Clean T z := by
  refine ⟨_, (regular_det k M).comp' F.regular_op, (F.det_iff _).mpr F.inj_t,
    fun z hz hq y hy a => F.mat_injective ?_⟩
  rw [map_mul, map_mul, ← sub_eq_zero]
  let Y := F.mat y * F.mat a - F.mat a * F.mat y
  have hy' := hy.map F.mat
  have ha := (F.commute_block hz a).map F.mat
  have hc : Commute (F.mat z) Y := (hy'.mul_right ha).sub_right (ha.mul_right hy')
  apply (F.det_iff z).mp hq
  rw [map_zero]
  change F.keep Y + (F.mat z * Y - Y * F.mat z) = 0
  rw [hc.eq, sub_self, add_zero]
  ext i j
  change (if F.w i = F.w j then Y i j else 0) = 0
  split
  next h =>
    unfold Y
    rw [mat_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, h, mul_comm,
      sub_self]
  next => rfl

end
end Frame
