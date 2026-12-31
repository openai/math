module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.DirChar
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Congruence

/-!
# Local conductors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

theorem conductor_le :
    ((eta χ).localComponent v.toPlace).conductor ≤ N.factorization v.p.val := by
  rw [LocalChar.conductor_le]
  intro u hu
  obtain ⟨h1,h2⟩ := (mem_filtration _ _ _).mp hu
  apply Units.ext
  change ((eta χ).localComponent v.toPlace u : ℂ) = _
  rw [eta_single _ _ _ h1 1, Int.cast_one, map_one, inv_one, Units.val_one]
  · rwa [Int.cast_one, norm_sub_rev]
  · intro w _; simp

private theorem test_nat {M : ℕ} [NeZero M] (hm : N = v.p.val * M)
    (hc : ((eta χ).localComponent v.toPlace).conductor ≤ M.factorization v.p.val)
    (n : ℕ) (hn : ¬v.p.val ∣ n) (hr : (n : ZMod M) = 1) : χ n = 1 := by
  have bound (w : FinPlace ℚ) : ‖(n : w.Comp) - 1‖ ≤ ‖(M : w.Comp)‖ := by
    simpa using (detect M (n - 1)).mp (by simp [hr]) w
  have hu := norm_one v hn
  let u : v.Compˣ := Units.mk0 n (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
  have hwu (w : FinPlace ℚ) (hw : w ≠ v) :
      ‖((n : ℤ) : w.Comp) - 1‖ ≤ ‖(N : w.Comp)‖ := by
    rw [hm, Nat.cast_mul, norm_mul, norm_other v w hw, one_mul, Int.cast_natCast]
    exact bound w
  have val : (eta χ).localComponent v.toPlace u = 1 :=
    (LocalChar.conductor_le _).mp hc ((mem_filtration v M u).mpr ⟨hu, bound v⟩)
  have e := eta_single v χ u hu n (by simp [u]) hwu
  simpa [val] using e.symm

private theorem factors {M : ℕ} [NeZero M] (hm : N = v.p.val * M)
    (hc : ((eta χ).localComponent v.toPlace).conductor ≤ M.factorization v.p.val) :
    χ.FactorsThrough M := by
  have hd : M ∣ N := hm ▸ dvd_mul_left _ _
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro a ha
  have hr := congrArg Units.val (show ZMod.unitsMap hd a = 1 from ha)
  rw [ZMod.unitsMap_val, Units.val_one] at hr
  have hn : ¬ v.p.val ∣ a.val.val := by
    intro h
    have h' : v.p.val ∣ N := hm ▸ dvd_mul_right _ _
    have d := Nat.dvd_gcd h h'
    rw [ZMod.val_coe_unit_coprime a |>.gcd_eq_one] at d
    exact v.p.prop.not_dvd_one d
  apply Units.ext
  change χ a = 1
  simpa using test_nat v χ hm hc _ hn (by rwa [← ZMod.cast_eq_val])

theorem conductor_eq (h : χ.IsPrimitive) :
    ((eta χ).localComponent v.toPlace).conductor = N.factorization v.p.val := by
  apply le_antisymm (conductor_le v χ)
  by_cases hd : v.p.val ∣ N
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact Nat.zero_le _
  obtain ⟨m,hm⟩ := hd
  have hm0 : m ≠ 0 := (mul_ne_zero_iff.mp (hm ▸ NeZero.ne N)).2
  have : NeZero m := ⟨hm0⟩
  have he : N.factorization v.p.val = 1 + m.factorization v.p.val := by
    rw [hm, Nat.factorization_mul v.p.prop.ne_zero hm0, Finsupp.add_apply,
      v.p.prop.factorization, Finsupp.single_eq_same]
  rw [he]
  by_contra! glt
  have f := factors v χ hm (by omega)
  have d : χ.conductor ∣ m := χ.conductor_dvd_of_mem_conductorSet f
  change χ.conductor = N at h
  rw [h,hm] at d
  exact (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0)
    v.p.prop.one_lt).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) d)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
