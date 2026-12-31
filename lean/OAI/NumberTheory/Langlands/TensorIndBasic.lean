module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.TensorIndCharacter
public import OAI.NumberTheory.Langlands.FRep.TensorIndMatrix

/-! # Tensor induction of parameters -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open RepresentationTheory.Langlands

theorem IndCycles.inv {G H ι : Type*} [Group G] [Group H]
    {f : H →* G} {g : G} {d : ι → ℕ} {r : ι → G} {h : ι → H} (c : IndCycles f g d r h) :
    IndCycles f g⁻¹ d r (fun i ↦ (h i)⁻¹) := by
  refine ⟨c.pos, fun i ↦ ?_, ?_⟩
  · rw [map_inv, inv_pow, eq_mul_inv_iff_mul_eq, mul_assoc, ← c.turn, inv_mul_cancel_left]
  · let e : Equiv.Perm (Σ i, Fin (d i)) := Equiv.sigmaCongrRight fun _ ↦ Fin.revPerm
    let p : Equiv.Perm (G ⧸ f.range) := MulAction.toPerm g
    convert (p.bijective.comp c.bijective).comp e.bijective using 1
    funext ⟨i, k⟩
    change (↑((g⁻¹) ^ k.val * r i) : G ⧸ f.range) = ↑(g * (g ^ k.rev.val * r i))
    have hp : g * g ^ k.rev.val = (g⁻¹) ^ k.val * g ^ d i := by
      rw [inv_pow, eq_inv_mul_iff_mul_eq, ← pow_succ', ← pow_add]
      congr 1
      rw [Fin.val_rev]
      omega
    rw [← mul_assoc g, hp, mul_assoc, c.turn, ← mul_assoc, coset_mul_apply]

namespace Param

variable {G : Type} {H : Type*} [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul G]
variable (P Q : Param H)

open Classical in
/-- Tensor induction. As for `ind`, we use zero if not along a finite-index open embedding. -/
@[no_expose] def tind (f : H →ₜ* G) : Param G :=
  if hf : GoodInd f then
    letI := hf.finiteIndex
    (P.rep.tind f.toMonoidHom hf.injective).toParam
      (P.isContinuous_rep.tind hf.isOpenEmbedding)
  else 0

variable {f : H →ₜ* G}

theorem tind_of_not_goodInd (hf : ¬ GoodInd f) : P.tind f = 0 := by rw [tind, dite_eq_right hf]

theorem char_tind_cycles (hf : GoodInd f)
    {g : G} {ι : Type*} [Fintype ι] {d : ι → ℕ}
    {r : ι → G} {h : ι → H} (c : IndCycles f.toMonoidHom g d r h) :
    (P.tind f).char g = ∏ i, P.char (h i) := by
  let := hf.finiteIndex
  rw [tind, dite_eq_left hf, FRep.char_toParam, FRep.char_tind_cycles _ _ c, char_rep]

theorem _root_.OAI.NumberTheory.Langlands.FRep.toParam_tind (X : FRep ℂ H) [f.toMonoidHom.range.FiniteIndex]
    (h : X.IsContinuous) (hf : GoodInd f) (s : CosetSection f.toMonoidHom := default) :
    (X.tind f.toMonoidHom hf.injective s).toParam (h.tind hf.isOpenEmbedding s) =
      (X.toParam h).tind f := by
  ext g
  obtain ⟨_, _, _, _, c⟩ := exists_indCycles f.toMonoidHom g
  rw [FRep.char_toParam, FRep.char_tind_cycles _ _ c s, char_tind_cycles _ hf c, FRep.char_toParam]

theorem dim_tind (hf : GoodInd f) :
    (P.tind f).dim = P.dim ^ f.toMonoidHom.range.index := by
  let := hf.finiteIndex
  rw [tind, dite_eq_left hf, FRep.dim_toParam, FRep.dim_tind, dim_rep]

theorem tind_one (hf : GoodInd f) : (1 : Param H).tind f = 1 := by
  ext g
  let := hf.finiteIndex
  obtain ⟨_, _, _, _, c⟩ := exists_indCycles f.toMonoidHom g
  rw [char_tind_cycles _ hf c]
  simp

variable (f)

@[simp] theorem tind_zero : (0 : Param H).tind f = 0 := by
  by_cases hf : GoodInd f
  · rw [← dim_eq_zero_iff, dim_tind _ hf, dim_zero, zero_pow hf.index_ne_zero]
  · exact tind_of_not_goodInd _ hf

@[simp] theorem tind_mul : (P * Q).tind f = P.tind f * Q.tind f := by
  by_cases hf : GoodInd f
  · ext g
    let := hf.finiteIndex
    obtain ⟨_, _, _, _, c⟩ := exists_indCycles f.toMonoidHom g
    simp [char_tind_cycles _ hf c, Finset.prod_mul_distrib]
  · simp [tind_of_not_goodInd _ hf]

@[simp] theorem dual_tind [ContinuousInv G] [ContinuousInv H] :
    (P.tind f).dual = P.dual.tind f := by
  by_cases hf : GoodInd f
  · ext g
    let := hf.finiteIndex
    obtain ⟨_, _, _, _, c⟩ := exists_indCycles f.toMonoidHom g
    rw [char_dual, char_tind_cycles _ hf c.inv, char_tind_cycles _ hf c]
    simp only [char_dual]
  · simp [tind_of_not_goodInd _ hf]

end Param
end OAI.NumberTheory.Langlands
