module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup

/-!
# Mumford–Tate groups via systems

In particular Hodge classes are rational Mumford–Tate invariants; the same
for tensors, with the corresponding action of the group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.MHS

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {M : MHS n} {N : MHS m}

lemma sys_isInvariant {v} : M.sys.IsInvariant v ↔ M.IsHodge v := by
  rw [RSys.isInvariant_iff, isHodge_iff_action, and_iff_right (isRationalPoint_top _)]
  rfl

lemma isHodge_iff_isHom {v} :
    M.IsHodge v ↔ unit.IsHom M (replicateCol Unit v) := by
  rw [← sys_isInvariant, ← sys_isHom, unit_sys]
  rfl

lemma isHodge_vec_iff {f : Matrix m n ℂ} :
    (M.dual.tens N).IsHodge (vec f) ↔ M.IsHom N f := by
  rw [← sys_isInvariant, tens_sys, dual_sys, RSys.isInvariant_vec_iff, sys_isHom]


variable (M)

theorem isHodge_iff_mt (v) :
    M.IsHodge v ↔ IsRationalPoint ℚ v ∧ ∀ g ∈ M.mt, g.val *ᵥ v = v := by
  rw [← sys_isInvariant, RSys.isInvariant_iff_group, sys_group]

theorem isSub_iff_mt (U) :
    M.IsSub U ↔ DefinedOver ℚ (SetLike.coe U) ∧ ∀ g ∈ M.mt, MatStable g.val U := by
  rw [← sys_isSub, RSys.isSub_iff_group, sys_group]

theorem endo_iff_mt (f) :
    M.IsHom M f ↔ IsRationalPoint ℚ f ∧ ∀ g ∈ M.mt, f * g.val = g.val * f := by
  rw [← sys_isHom, RSys.isHom_self_iff_group, sys_group]

lemma mt_eval (e : TensorExpr) : (M.eval e).mt = M.mt.map e.eval := by
  rw [← sys_group, eval_sys, RSys.group_eval, sys_group]

lemma isHodge_eval_iff (e : TensorExpr) (v) :
    (M.eval e).IsHodge v ↔ IsRationalPoint ℚ v ∧ ∀ g ∈ M.mt, (e.eval g).val *ᵥ v = v := by
  simp [isHodge_iff_mt, mt_eval, Subgroup.mem_map]

lemma isSub_eval_iff (e : TensorExpr) (U) :
    (M.eval e).IsSub U ↔
      DefinedOver ℚ (SetLike.coe U) ∧ ∀ g ∈ M.mt, MatStable (e.eval g).val U := by
  simp [isSub_iff_mt, mt_eval, Subgroup.mem_map]

end OAI.NumberTheory.Transcendence.Groups.MHS
