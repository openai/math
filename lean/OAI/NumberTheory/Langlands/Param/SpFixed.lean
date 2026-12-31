module

public import OAI.NumberTheory.Langlands.Param.Sp
public import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Fixed spaces on products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (A : Param G) (S : Subgroup G) [S.Normal]

section Box
variable (B : Param H) (T : Subgroup H) [T.Normal]

open _root_.ContinuousMonoidHom

omit [S.Normal] [T.Normal] in
private theorem map_prod_fst : (S.prod T).map (fst G H) = S := by
  ext
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.1
  · exact fun hx => ⟨(_, 1), ⟨hx, T.one_mem⟩, rfl⟩

omit [S.Normal] [T.Normal] in
private theorem map_prod_snd : (S.prod T).map (snd G H) = T := by
  ext
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.2
  · exact fun hx => ⟨(1, _), ⟨S.one_mem, hx⟩, rfl⟩

private theorem fixed_box_left :
    (A.box B).fixed (S.prod ⊥) = (A.fixed S).box B := by
  have ht : (B.comp (snd G H)).TrivialOn (S.prod ⊥) :=
    B.trivialOn_bot.comp_of_map_le _ (map_prod_snd ..).le
  rw [box, mul_comm, ht.fixed_mul, A.fixed_comp _ _ _ (map_prod_fst ..), mul_comm, box]

private theorem fixed_box_right :
    (A.box B).fixed ((⊥ : Subgroup G).prod T) = A.box (B.fixed T) := by
  have ht : (A.comp (fst G H)).TrivialOn ((⊥ : Subgroup G).prod T) :=
    A.trivialOn_bot.comp_of_map_le _ (map_prod_fst ..).le
  rw [box, ht.fixed_mul, B.fixed_comp _ _ _ (map_prod_snd ..), box]

omit [TopologicalSpace G] [TopologicalSpace H] [S.Normal] [T.Normal] in
theorem prod_eq_sup :
    S.prod T = S.prod ⊥ ⊔ (⊥ : Subgroup G).prod T := by
  apply le_antisymm _ (sup_le (Subgroup.prod_mono le_rfl bot_le) (Subgroup.prod_mono bot_le le_rfl))
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [show (x, y) = (x, (1 : H)) * (1, y) from by simp]
  apply Subgroup.mul_mem
  · exact Subgroup.mem_sup_left ⟨hx, Subgroup.one_mem _⟩
  · exact Subgroup.mem_sup_right ⟨Subgroup.one_mem _, hy⟩

theorem fixed_box : (A.box B).fixed (S.prod T) = (A.fixed S).box (B.fixed T) := by
  simp only [show S.prod T = _ from prod_eq_sup S T, fixed_sup, fixed_box_left,
    fixed_box_right]

theorem fixedDim_box : (A.box B).fixedDim (S.prod T) = A.fixedDim S * B.fixedDim T := by
  rw [← dim_fixed, fixed_box, dim_box, dim_fixed, dim_fixed]

end Box

variable (P : Param (G × SU2)) (h : ℕ)

theorem fixed_sym_top : (sym h).fixed ⊤ = if h = 0 then 1 else 0 := by
  classical
  rw [fixed_top, fixedDim_top, ← sym_zero, (simple_sym 0).homDim (simple_sym h)]
  simp only [sym_inj]
  by_cases he : h = 0
  · simp [he]
  · simp [he, Ne.symm he]

theorem fixed_sp_bot : (A.sp h).fixed (S.prod ⊥) = (A.fixed S).sp h := by
  rw [sp_eq_box, fixed_box, fixed_bot, sp_eq_box]

theorem trivialOn_sp_bot : (A.sp h).TrivialOn (S.prod ⊥) ↔ A.TrivialOn S := by
  rw [← fixed_eq_self, fixed_sp_bot, sp_inj_left, fixed_eq_self]

theorem multSp_fixed :
    (P.fixed (S.prod ⊥)).multSp h = (P.multSp h).fixed S := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp =>
    rw [fixed_sp_bot, multSp_sp, multSp_sp]
    split <;> simp

theorem fixed_prod_top :
    P.fixed (S.prod ⊤) = ((P.multSp 0).fixed S).sp 0 := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*]
  | sp =>
    rw [multSp_sp, sp_eq_box, fixed_box, fixed_sym_top]
    split
    · rw [sp_eq_box, sym_zero]
    · simp

theorem trivialOn_prod_bot :
    P.TrivialOn (S.prod ⊥) ↔ ∀ j, (P.multSp j).TrivialOn S := by
  constructor
  · intro hp j
    rw [← fixed_eq_self, ← multSp_fixed, hp.fixed]
  · intro hp
    rw [← fixed_eq_self]
    exact ext_multSp (fun j => (multSp_fixed ..).trans (hp j).fixed)

theorem trivialOn_prod_top :
    P.TrivialOn (S.prod ⊤) ↔ ∃ B : Param G, B.TrivialOn S ∧ P = B.sp 0 := by
  rw [← fixed_eq_self, fixed_prod_top]
  exact ⟨fun e => ⟨_, trivialOn_fixed .., e.symm⟩,
    by rintro ⟨B, hb, rfl⟩; simp [hb.fixed]⟩

theorem trivialOn_sp_zero_top : (A.sp 0).TrivialOn (S.prod ⊤) ↔ A.TrivialOn S := by
  rw [← fixed_eq_self, fixed_prod_top, sp_inj_left, multSp_sp, ite_eq_left rfl, fixed_eq_self]

theorem trivialOn_sp_top (ha : A ≠ 0) :
    (A.sp h).TrivialOn (S.prod ⊤) ↔ h = 0 ∧ A.TrivialOn S := by
  by_cases he : h = 0
  · simp [he, trivialOn_sp_zero_top]
  · rw [← fixed_eq_self, fixed_prod_top, eq_comm]
    simp [he, ha]

end OAI.NumberTheory.Langlands.Param
