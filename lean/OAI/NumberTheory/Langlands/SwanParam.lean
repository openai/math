module

public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.FRep.Swan
public import OAI.NumberTheory.Langlands.FiniteTime
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.FRep.SwanOps
import OAI.NumberTheory.Langlands.FRep.SwanTensor
import OAI.NumberTheory.Langlands.AverageParam

/-!
# Swan conductor of parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open UpperRam

variable {W V : Type*} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]
  [Group V] [TopologicalSpace V] [WeilDegree V] [UpperRam V]

namespace Param

variable (P Q : Param W)

theorem ramFinite_rep : P.rep.RamFinite :=
  P.isContinuous_rep.ramFinite

theorem swan_nonneg : 0 ≤ P.swan :=
  P.rep.swan_nonneg

@[simp] theorem swan_rep : P.rep.swan = P.swan := rfl

@[simp] theorem swan_zero : (0 : Param W).swan = 0 :=
  rep_zero.swan.trans FRep.swan_zero

@[simp] theorem swan_one : (1 : Param W).swan = 0 :=
  rep_one.swan.trans FRep.swan_one

@[simp] theorem swan_add : (P + Q).swan = P.swan + Q.swan :=
  (P.rep_add Q).swan.trans (FRep.swan_prod P.ramFinite_rep Q.ramFinite_rep)

/-- The additive map for `swan`. -/
def swanHom : Param W →+ ℝ where
  toFun x := x.swan
  map_zero' := swan_zero ..
  map_add' _ _ := swan_add ..

@[simp] theorem swanHom_apply (x : Param W) : swanHom x = x.swan := rfl

@[simp] theorem swan_sum {ι : Type*} (s : Finset ι) (p : ι → Param W) :
    (∑ i ∈ s, p i).swan = ∑ i ∈ s, (p i).swan :=
  map_sum swanHom p s

@[simp] theorem swan_multiset_sum (s : Multiset (Param W)) :
    s.sum.swan = (s.map (·.swan)).sum :=
  map_multiset_sum swanHom s

@[simp] theorem swan_nsmul (n : ℕ) (x : Param W) :
    (n • x).swan = n • x.swan :=
  map_nsmul swanHom n x

theorem swan_mono : Monotone (swan (W := W)) := by
  rintro A B ⟨C, rfl⟩
  rw [swan_add]
  exact le_add_of_nonneg_right C.swan_nonneg

theorem swan_mul_le :
    (P * Q).swan ≤ P.dim * Q.swan + Q.dim * P.swan := by
  rw [← swan_rep, (P.rep_mul Q).swan]
  exact FRep.swan_tensor_le P.ramFinite_rep Q.ramFinite_rep

theorem le_swan_mul :
    P.dim * Q.swan ≤ (P * Q).swan + Q.dim * P.swan := by
  rw [← (P * Q).swan_rep, (P.rep_mul Q).swan]
  exact FRep.le_swan_tensor P.ramFinite_rep Q.ramFinite_rep

theorem swan_mul_of_zero (h : P.swan = 0) :
    (P * Q).swan = P.dim * Q.swan := by
  apply le_antisymm
  · simpa [h] using P.swan_mul_le Q
  · simpa [h] using P.le_swan_mul Q

@[simp] theorem swan_twist (s : ℂ) : (P.twist s).swan = P.swan := by
  refine (P.rep_twist s).swan.trans (P.rep.swan_twist _ ?_)
  intro g hg
  have : WeilDegree.deg g = 0 := hg
  change HasTime.expChar W s g = 1
  simp [WeilDegree.time_eq, this]

@[simp] theorem swan_dual : P.dual.swan = P.swan := by
  refine P.rep_dual.swan.trans (P.rep.swan_dual ?_)
  intro r
  exact P.semisimple_rep.comp_time P.isContinuous_rep
    ⟨(ram r).subtype, continuous_subtype_val⟩

theorem swan_comp (f : V →ₜ* W) (h : ∀ r, (ram r).map f.toMonoidHom = ram r) :
    (P.comp f).swan = P.swan :=
  (P.rep_comp f).swan.trans (P.rep.swan_comp _ h)

theorem swan_eq_zero_iff : P.swan = 0 ↔ ∀ r, 0 < r → P.TrivialOn (ram r) :=
  FRep.swan_eq_zero_iff P.ramFinite_rep

end Param

@[simp] theorem FRep.swan_toParam {X : FRep ℂ W} (h : X.IsContinuous) :
    (X.toParam h).swan = X.swan := by
  have he : (X.toParam h).rep.ramCodim = X.ramCodim := by
    funext r
    have : CompactSpace (ram (W := W) r) := isCompact_iff_compactSpace.mp (compact_ram W r)
    rw [ramCodim, ramCodim, Param.fixedDim_rep, fixedDim_toParam, Param.dim_rep, dim_toParam]
  rw [Param.swan, FRep.swan, he]
  rfl

end OAI.NumberTheory.Langlands
