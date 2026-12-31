module

public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI

/-!
# Limit specialization to fixed rows

`Row.Limit.fixed u C` for constant rows; `LMS.VLimit.toLimit`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open Filter Topology
variable {ι : Type*} (u : Ultrafilter ι) (C : Ac) [Tensor C] [Rows C]

namespace Row.Limit

def fixed : Limit u (fun _ => C) C where
  Rep a A := ∀ᶠ i in u, a i = A
  Mark e _ _ _ f := f ≍ e
  surj A := ⟨fun _ => A, Eventually.of_forall fun _ => rfl⟩
  rep_iff ha := ⟨fun hb => (ha.and hb).mono fun _ h => h.1.trans h.2.symm,
    fun hab => (ha.and hab).mono fun _ h => h.2.symm.trans h.1⟩
  ae_same ha hb h := by
    filter_upwards [ha, hb] with i h₁ h₂; rw [h₁, h₂]; exact h
  tendsto_ratio ha hb _ := tendsto_const_nhds.congr' (by
    filter_upwards [ha, hb] with i h₁ h₂
    rw [h₁, h₂])
  rep_one := Eventually.of_forall fun _ => rfl
  rep_mul ha hb := (ha.and hb).mono fun _ h => congrArg₂ _ h.1 h.2
  rep_sum ha hb _ _ := by
    filter_upwards [ha, hb] with i h₁ h₂; cases h₁; cases h₂; rfl
  ae_mark ha hb e := by
    filter_upwards [ha, hb] with i h₁ h₂; cases h₁; cases h₂
    exact ⟨e, .rfl, fun _ hf => eq_of_heq hf⟩
  mark_refl ha := by
    filter_upwards [ha] with i rfl; rfl
  mark_symm ha hb _ := by
    filter_upwards [ha, hb] with i rfl rfl _ rfl; rfl
  mark_trans ha hb hx _ _ := by
    filter_upwards [ha, hb, hx] with i rfl rfl rfl _ rfl _ rfl; rfl
  mark_mul ha hb hx hy _ _ := by
    filter_upwards [ha, hb, hx, hy] with i rfl rfl rfl rfl _ rfl _ rfl; rfl
  mark_sum ha hb hx hy _ _ _ _ := by
    filter_upwards [ha, hb, hx, hy] with i rfl rfl rfl rfl _ rfl _ rfl; rfl
  mark_sumAssoc ha hb hx _ _ _ _ := by
    filter_upwards [ha, hb, hx] with i rfl rfl rfl; rfl
  mark_sumComm ha hb _ _ := by
    filter_upwards [ha, hb] with i rfl rfl; rfl
  mark_mulAssoc ha hb hx := by
    filter_upwards [ha, hb, hx] with i rfl rfl rfl; rfl
  mark_mulComm ha hb := by
    filter_upwards [ha, hb] with i rfl rfl; rfl
  mark_oneMul ha := by
    filter_upwards [ha] with i rfl; rfl
  mark_mulOne ha := by
    filter_upwards [ha] with i rfl; rfl
  mark_sumMul ha hb hx _ _ := by
    filter_upwards [ha, hb, hx] with i rfl rfl rfl; rfl
  mark_mulSum ha hb hx _ _ := by
    filter_upwards [ha, hb, hx] with i rfl rfl rfl; rfl
  mark_shear ha := by
    filter_upwards [ha] with i rfl; rfl

variable {C}

theorem fixed_rep (A : Row C) : (fixed u C).Rep (fun _ => A) A :=
  Eventually.of_forall fun _ => rfl

theorem fixed_mark {A B : Row C} (e : A.Iso B) (i : ι) : (fixed u C).Mark e i e := HEq.rfl

end Row.Limit

namespace LMS
variable {u C} {t : Bool} {S : ι → LMS C t} {T : LMS C}

def VLimit.toLimit (L : VLimit (Row.Limit.fixed u C) S T) : Limit u S T where
  row A := L.row (Row.Limit.fixed_rep u A)
  rep_act hx e := L.rep_act (Row.Limit.fixed_rep u _) hx e (fun _ => e)
    (Eventually.of_forall (Row.Limit.fixed_mark u e))
  rep_sum hx hy h := L.rep_sum hx hy h (fun _ => h)
  rep_mul hx hy := L.rep_mul hx hy

theorem VLimit.row_toLimit (L : VLimit (Row.Limit.fixed u C) S T) (A : Row C) :
    L.toLimit.row A = L.row (Row.Limit.fixed_rep u A) := rfl

universe v

theorem VLimitTheory.limitTheory [VLimitTheory.{v}] : LimitTheory.{v} where
  exists_limit u _ _ _ S := by
    obtain ⟨T, ⟨L⟩⟩ := VLimitTheory.exists_vlimit (Row.Limit.fixed u _) S
    exact ⟨T, ⟨L.toLimit⟩⟩

end LMS
end OAI.NumberTheory.Langlands
