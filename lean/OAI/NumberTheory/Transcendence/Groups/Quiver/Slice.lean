module

public import OAI.NumberTheory.Transcendence.Groups.Quiver.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Slicing in tensor quivers

The linear **shifts** on operator space commute.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker

/-! ## More matrix squares -/

section

variable {m n k R : Type*} [Fintype m] [Fintype n] [Fintype k] [CommRing R]

lemma msq_dummy_left [DecidableEq k] {X : Matrix (k × n) (k × n) R}
    {Y : Matrix (k × m) (k × m) R} {f : Matrix n m R} :
    X * (1 ⊗ₖ f) = (1 ⊗ₖ f) * Y ↔
    ∀ i j, X.submatrix (i, ·) (j, ·) * f = f * Y.submatrix (i, ·) (j, ·) := by
  simp only [← Matrix.ext_iff, Prod.forall]
  simp [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.one_apply]

  exact forall_congr' fun _ => forall_comm

lemma msq_dummy_right [DecidableEq k] {X : Matrix (n × k) (n × k) R}
    {Y : Matrix (m × k) (m × k) R} {f : Matrix n m R} :
    X * (f ⊗ₖ 1) = (f ⊗ₖ 1) * Y ↔
    ∀ i j, X.submatrix (·, i) (·, j) * f = f * Y.submatrix (·, i) (·, j) := by
  simp only [← Matrix.ext_iff, Prod.forall]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  exact ⟨fun h i j b c => h b i c j, fun h b i c j => h i j b c⟩

lemma msq_reindex_col {f : Matrix n m R} {A : Matrix m m R} {B : Matrix n n R}
    (e : k ≃ m) (h : f * A = B * f) :
    f.submatrix id e * A.submatrix e e = B * f.submatrix id e := by
  rw [submatrix_mul_equiv, h]
  rfl

end

namespace TensorQuiver

variable {V : Type*} (Q : TensorQuiver V)

/-- Operator space. -/
def ops : Submodule ℂ Q.Family where
  carrier := {g | Q.IsOp g}
  zero_mem' := ⟨by simp⟩
  add_mem' := fun {g h} hg hh => ⟨fun v w a ha => by
    rw [Pi.add_apply, Pi.add_apply, Matrix.add_mul, hg.comm v w a ha,
      hh.comm v w a ha, Matrix.mul_add]⟩
  smul_mem' := fun c {g} hg => ⟨fun v w a ha => by
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, hg.comm v w a ha, Matrix.mul_smul]⟩

variable {Q}

lemma Intertwines.sq {v w : V} {f : Matrix (Q.d w) (Q.d v) ℂ}
    (hf : Q.Intertwines v w f) (g : Q.ops) :
    f * g.val v = g.val w * f :=
  (hf _ g.prop).symm

namespace Coherent

variable (h : Q.Coherent) (g : Q.ops)

/-- How an operator acts on the tensor product. -/
def pair (v w : V) : Matrix (Q.d v × Q.d w) (Q.d v × Q.d w) ℂ :=
  (h.stable v w g.val g.prop).choose

lemma pair_sq (v w : V) :
    Q.incl v w * h.pair g v w = g.val (Q.prod v w) * Q.incl v w :=
  (h.stable v w g.val g.prop).choose_spec.symm

lemma pair_add (x : Q.ops) (v w : V) :
    h.pair (g + x) v w = h.pair g v w + h.pair x v w := by
  apply mat_cancel_left (h.injective v w)
  rw [Matrix.mul_add, pair_sq, pair_sq, pair_sq, ← Matrix.add_mul]
  rfl

lemma pair_smul (c : ℂ) (v w : V) :
    h.pair (c • g) v w = c • h.pair g v w := by
  apply mat_cancel_left (h.injective v w)
  rw [Matrix.mul_smul, pair_sq, pair_sq, ← Matrix.smul_mul]
  rfl

lemma pair_arr (u v w : V) (a : Matrix (Q.d w) (Q.d v) ℂ) (ha : Q.arr v w a) :
    h.pair g u w * (1 ⊗ₖ a) = (1 ⊗ₖ a) * h.pair g u v := by
  refine (msq_cancel_left (h.pair_sq g u w) (h.injective u w) ?_).symm
  obtain ⟨f, hf, he⟩ := h.natural u v w a ha
  rw [← he]
  exact msq_comp (hf.sq g) (h.pair_sq g u v)

lemma pair_swap (v w : V) :
    h.pair g v w = (h.pair g w v).submatrix Prod.swap Prod.swap := by
  obtain ⟨f, hf, he⟩ := h.symmetry w v
  have h' := msq_comp (hf.sq g) (h.pair_sq g w v)
  rw [he] at h'
  apply mat_cancel_left (h.injective v w)
  exact (h.pair_sq g v w).trans (msq_reindex_col (Equiv.prodComm _ _) h').symm

/-- Shift: take the operator acting on w as the i, j block
of the action on v⊗w. -/
def shift (v : V) (i j : Q.d v) : Module.End ℂ Q.ops where
  toFun x :=
    ⟨fun w => (h.pair x v w).submatrix (i, ·) (j, ·),
      ⟨fun a b f hf => msq_dummy_left.mp (h.pair_arr x v a b f hf) i j⟩⟩
  map_add' _ _ := Subtype.ext (funext fun w => congrArg
    (·.submatrix (i, ·) (j, ·)) (h.pair_add _ _ v w))
  map_smul' _ _ := Subtype.ext (funext fun w => congrArg
    (·.submatrix (i, ·) (j, ·)) (h.pair_smul _ _ v w))

lemma shift_apply (v w : V) (i j : Q.d v) :
    (h.shift v i j g).val w = (h.pair g v w).submatrix (i, ·) (j, ·) := rfl

lemma shift_apply' (w v : V) (i j : Q.d v) :
    (h.shift v i j g).val w = (h.pair g w v).submatrix (·, i) (·, j) := by
  rw [shift_apply, h.pair_swap g v w]
  rfl

lemma shift_exchange (v w : V) (i j : Q.d v) (k l : Q.d w) :
    (h.shift v i j g).val w k l = (h.shift w k l g).val v i j := by
  rw [shift_apply']
  rfl

lemma pair_unit (v : V) :
    h.pair g Q.unit v = (g.val v).submatrix Prod.snd Prod.snd := by
  obtain ⟨_⟩ := h.unit_unique
  let e : Q.d Q.unit × Q.d v ≃ Q.d v := Equiv.uniqueProd _ _
  have he := msq_reindex_col e ((h.unit v default).sq g)
  change (Q.incl Q.unit v).submatrix id (e.symm ∘ e) * _ =
    _ * (Q.incl Q.unit v).submatrix id (e.symm ∘ e) at he
  rw [Equiv.symm_comp_self, submatrix_id_id] at he
  exact mat_cancel_left (h.injective Q.unit v) ((h.pair_sq g Q.unit v).trans he.symm)

lemma shift_unit (i j : Q.d Q.unit) : h.shift Q.unit i j = 1 := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun v => ?_)
  rw [shift_apply, pair_unit]
  rfl

lemma shift_apply_unit (v : V) (i j : Q.d v) (k l : Q.d Q.unit) :
    (h.shift v i j g).val Q.unit k l = g.val v i j := by
  rw [shift_exchange, shift_unit]
  rfl

/-- Triple action from the right bracketing. -/
def triple (u v w : V) :
    Matrix (Q.d u × Q.d v × Q.d w) (Q.d u × Q.d v × Q.d w) ℂ :=
  of fun i j => h.pair (h.shift u i.1 j.1 g) v w i.2 j.2

lemma right_sq (u v w : V) :
    Q.right u v w * h.triple g u v w = g.val _ * Q.right u v w := by
  apply msq_comp (h.pair_sq g u (Q.prod v w))
  symm
  apply msq_dummy_left.mpr
  intro i j
  exact (h.pair_sq (h.shift u i j g) v w).symm

lemma left_sq (u v w : V) :
    Q.left u v w * h.triple g u v w = g.val _ * Q.left u v w := by
  obtain ⟨f, hf, he⟩ := h.assoc u v w
  rw [← he]
  exact msq_comp (hf.sq g) (h.right_sq g u v w)

lemma triple_app_last (u v w : V) (i j : Q.d w) :
    (h.triple g u v w).submatrix (fun p : Q.d u × Q.d v => (p.1, p.2, i))
      (fun p => (p.1, p.2, j)) =
        h.pair (h.shift w i j g) u v := by
  let e := Equiv.prodAssoc (Q.d u) (Q.d v) (Q.d w)
  have he :
      h.pair g (Q.prod u v) w * (Q.incl u v ⊗ₖ 1) =
        (Q.incl u v ⊗ₖ 1) * (h.triple g u v w).submatrix e e := by
    symm
    apply msq_cancel_left (h.pair_sq g (Q.prod u v) w) (h.injective _ _)
    exact msq_reindex_col e (h.left_sq g u v w)
  have he' := msq_dummy_right.mp he i j
  rw [← shift_apply'] at he'
  exact mat_cancel_left (h.injective u v) (he'.symm.trans (h.pair_sq _ u v).symm)

lemma double_shift (u v w : V) (i j : Q.d u) (k l : Q.d v) (a b : Q.d w) :
    (h.shift v k l (h.shift u i j g)).val w a b =
      h.pair (h.shift w a b g) u v (i, k) (j, l) :=
  congrFun (congrFun (h.triple_app_last g u v w a b) (i, k)) (j, l)

/-- All shifts commute. -/
lemma commute_shift (u v : V) (i j : Q.d u) (k l : Q.d v) :
    Commute (h.shift u i j) (h.shift v k l) := by
  refine LinearMap.ext fun x => Subtype.ext (funext fun w => Matrix.ext fun a b => ?_)
  rw [Module.End.mul_apply, Module.End.mul_apply, double_shift, double_shift,
    h.pair_swap _ v u]
  rfl

end Coherent
end TensorQuiver
end OAI.NumberTheory.Transcendence.Groups
