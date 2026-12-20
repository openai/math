module
public import OAI.NumberTheory.RankCircuits.LT.Base.Tight

/-! Compact cover at discrete dial. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Ade

variable {K : Type} [Field K] [NumberField K]

lemma dome_high (K : Type) [Field K] [NumberField K] {s} (hs : 0 < s) :
    1 < mass (dial K s) := by
  rw [mass_dial]
  exact one_lt_pow₀ (Real.one_lt_exp_iff.mpr hs) Module.finrank_pos.ne'

lemma dome_zpow (x : (Ade K)ˣ) (j : ℤ) : mass (x^j) = mass x ^ j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add, mass_mul, ih, zpow_add₀ (mass_pos x).ne', zpow_one, zpow_one]
  | pred j ih =>
    rw [sub_eq_add_neg,zpow_add,mass_mul,ih,zpow_add₀ (mass_pos x).ne']
    simp

lemma dome (K : Type) [Field K] [NumberField K] {s} (hs : 0 < s) :
    ∃ c : Set (Ade K)ˣ, IsCompact c ∧
      ∀ x, ∃ a, ∃ j : ℤ, diagU a * dial K s ^ j * x ∈ c := by
  let d := dial K s
  obtain ⟨c,hc,k⟩ := cocompactU K zero_lt_one (mass d)
  refine ⟨c,hc,fun x => ?_⟩
  obtain ⟨j,hj,hj'⟩ := exists_mem_Ico_zpow (mass_pos x) (dome_high K hs)
  have e : mass (x / d^j) ∈ Set.Icc 1 (mass d) := by
    have m : 0 < mass d ^ j := zpow_pos (mass_pos _) _
    rw [mass_div,dome_zpow]
    refine ⟨(one_le_div m).mpr hj, (div_le_iff₀ m).mpr ?_⟩
    rw [mul_comm, ← zpow_add_one₀ (mass_pos d).ne']
    exact hj'.le
  obtain ⟨a,ha⟩ := k _ e
  refine ⟨a,-j,?_⟩
  rw [mul_assoc,mul_comm _ x,zpow_neg,mul_comm,←div_eq_mul_inv]
  exact ha

end OAI.NumberTheory.RankCircuits.LT.Ade
