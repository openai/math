module

public import OAI.NumberTheory.Langlands.WD.Class.WDClassIndDefs
public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.UpperRam.RamExtension
public import OAI.NumberTheory.Langlands.Extensions.Multiset.ExpandDefs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.WD.WDIndBasic
import OAI.NumberTheory.Langlands.InertiaInd
import OAI.NumberTheory.Langlands.FRep.SwanInd
import OAI.NumberTheory.Langlands.FRep.SwanOps
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.WD.WDArtin
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# WD factors and induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open Extensions

open WeilDegree UpperRam

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
    {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    (D : WD k W) (x : Class k W)

section

variable (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

theorem dim_eulerPart_ind :
    (D.ind f hf ho).eulerPart.dim = hf.d * D.eulerPart.dim := by
  rw [eulerPart, FRep.dim_fixed, (D.ker_ind f hf ho).fixedDim, D.ker.fixedDim_ind_inertia hf]
  rfl

theorem euler_ind :
    (D.ind f hf ho).euler = Polynomial.expand k hf.d D.euler := by
  rw [euler, eulerPart, ((D.ker_ind f hf ho).fixed _).euler]
  exact D.ker.euler_fixed_ind_inertia hf

theorem eulerRoots_ind [IsAlgClosed k] :
    (D.ind f hf ho).eulerRoots = D.eulerRoots.expandRoots hf.d := by
  rw [eulerRoots, eulerPart, ((D.ker_ind f hf ho).fixed _).roots]
  exact D.ker.roots_fixed_ind_inertia hf

theorem unramified_ind (hi : Function.Injective f) (hd : D.r.dim ≠ 0) :
    (D.ind f hf ho).Unramified ↔ D.Unramified ∧ inertia W' ≤ f.range := by
  have hr : 1 ≤ f.range.relIndex (inertia W') :=
    Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  rw [unramified_iff, dim_eulerPart_ind, r_ind, FRep.dim_ind _ hi,
    hf.index_range, mul_comm _ hf.d, mul_assoc, mul_right_inj' hf.d_pos.ne',
    unramified_iff, ← Subgroup.relIndex_eq_one]
  constructor
  · intro h
    have he : D.eulerPart.dim = D.r.dim :=
      D.dim_eulerPart_le.antisymm (by rw [h]; simpa using Nat.mul_le_mul_right D.r.dim hr)
    refine ⟨he, mul_right_cancel₀ hd ?_⟩
    rw [← h, one_mul, he]
  · rintro ⟨h, h'⟩
    rw [h, h', one_mul]

theorem Class.euler_ind :
    (x.ind f hf ho).euler = Polynomial.expand k hf.d x.euler := by
  rw [ind, euler_cl, WD.euler_ind]
  rfl

theorem Class.eulerRoots_ind [IsAlgClosed k] :
    (x.ind f hf ho).eulerRoots = x.eulerRoots.expandRoots hf.d := by
  rw [ind, eulerRoots_cl, WD.eulerRoots_ind]
  rfl

end

variable [UpperRam W] [UpperRam W']
    {f : W →ₜ* W'} [f.toMonoidHom.range.FiniteIndex]
    {g : ℝ ≃o ℝ} {e δ : ℕ} (h : Extension f g e δ)

theorem artin_ind :
    (D.ind f.toMonoidHom h.compatible h.isOpenEmbedding.isOpenMap).artin =
      h.compatible.d * (D.artin + D.r.dim * δ) := by
  have hi : Function.Injective f.toMonoidHom := h.isOpenEmbedding.injective
  rw [artin, artin, dim_eulerPart_ind, r_ind, FRep.dim_ind _ hi, h.index,
    FRep.swan_ind h D.openKer.ramFinite]
  push_cast
  ring

theorem Class.artin_ind :
    (x.ind f.toMonoidHom h.compatible h.isOpenEmbedding.isOpenMap).artin =
      h.compatible.d * (x.artin + x.r.dim * δ) := by
  rw [ind, artin_cl, WD.artin_ind _ h, Class.artin, r, FRep.Class.dim_cl]

end OAI.NumberTheory.Langlands.WD
