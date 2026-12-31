module

public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.Weight.RankedWeight

/-!
# Rescaling homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Weight

variable (c : PosReal) (L : Type*) [Lattice L] [BoundedOrder L] [Ranked L]

/-- Weighting. -/
def mkRankHom : RankHom L (Weight c L) where
  toFun := mk
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  scale := c
  scale_nonneg := c.property.le
  rk_apply' _ := rfl

/-- Unweighting. -/
def valRankHom : RankHom (Weight c L) L where
  toFun := val
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  scale := (c : ℝ)⁻¹
  scale_nonneg := inv_nonneg.mpr c.property.le
  rk_apply' _ := (inv_mul_cancel_left₀ c.property.ne' _).symm

@[simp] theorem mkRankHom_apply (x : L) : mkRankHom c L x = mk x := rfl
@[simp] theorem mkRankHom_scale : (mkRankHom c L).scale = c := rfl
@[simp] theorem valRankHom_apply (x : Weight c L) : valRankHom c L x = x.val := rfl
@[simp] theorem valRankHom_scale : (valRankHom c L).scale = (c : ℝ)⁻¹ := rfl

@[simp] theorem valRankHom_comp_mkRankHom :
    (valRankHom c L).comp (mkRankHom c L) = RankHom.id L :=
  RankHom.ext (fun _ => rfl) (inv_mul_cancel₀ c.property.ne')

@[simp] theorem mkRankHom_comp_valRankHom :
    (mkRankHom c L).comp (valRankHom c L) = RankHom.id (Weight c L) :=
  RankHom.ext (fun _ => rfl) (mul_inv_cancel₀ c.property.ne')

end OAI.NumberTheory.Langlands.Weight
