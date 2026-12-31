module

public import OAI.NumberTheory.Langlands.TensorIndBasic

/-! # Power trace formula in the single cycle case -/

public section

namespace OAI.NumberTheory.Langlands

theorem IndCycles.pow_transitive {G H : Type*} [Group G] [Group H]
    {f : H →* G} [f.range.FiniteIndex] {g : G} {d : ℕ} {h : H}
    (hd : d = f.range.index) (hh : f h = g ^ d)
    (hb : ∀ n : ℕ, g ^ n ∈ f.range → d ∣ n) (a : ℕ) :
    IndCycles f (g ^ a) (fun _ : Fin (d.gcd a) ↦ d / d.gcd a)
      (fun i ↦ g ^ i.val) (fun _ ↦ h ^ (a / d.gcd a)) := by
  have pd : 0 < d := by rw [hd, Subgroup.index]; exact Nat.card_pos
  have pg := Nat.gcd_pos_of_pos_left a pd
  refine ⟨fun _ ↦ Nat.div_pos (Nat.le_of_dvd pd (Nat.gcd_dvd_left ..)) pg, fun i ↦ ?_, ?_⟩
  · rw [map_pow, hh, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, add_comm]
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left d a),
      ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right d a), mul_comm a d]
  let := Fintype.ofFinite (G ⧸ f.range)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · have key (m n : ℕ) (e : (↑(g ^ m) : G ⧸ f.range) = ↑(g ^ n)) : m ≡ n [MOD d] := by
      wlog hmn : m ≤ n generalizing m n
      · exact (this n m e.symm (le_of_not_ge hmn)).symm
      apply (Nat.modEq_iff_dvd' hmn).mpr
      apply hb
      have eq : g ^ n = g ^ m * g ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
      simpa only [eq, inv_mul_cancel_left] using QuotientGroup.eq.mp e
    rintro ⟨i, k⟩ ⟨j, l⟩ e
    simp only [← pow_mul, ← pow_add] at e
    have e₁ := key _ _ e
    have e₂ := e₁.of_dvd (Nat.gcd_dvd_left d a)
    have ha n : a * n ≡ 0 [MOD d.gcd a] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right d a) _)
    obtain rfl : i = j := Fin.ext
      ((((ha _).trans (ha _).symm).add_left_cancel e₂).eq_of_lt_of_lt i.isLt j.isLt)
    have e₃ := (Nat.ModEq.add_right_cancel .rfl e₁).cancel_left_div_gcd pd
    obtain rfl : k = l := Fin.ext (e₃.eq_of_lt_of_lt k.isLt l.isLt)
    rfl
  · simp [Fintype.card_sigma, Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)]
    rw [hd, Subgroup.index, Nat.card_eq_fintype_card]

namespace Param

theorem char_tind_pow_transitive {G : Type} {H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [SeparatelyContinuousMul G]
    (P : Param H) {f : H →ₜ* G} (hf : GoodInd f) {g : G} {d : ℕ} {h : H}
    (hd : d = f.toMonoidHom.range.index) (hh : f h = g ^ d)
    (hb : ∀ n : ℕ, g ^ n ∈ f.toMonoidHom.range → d ∣ n) (a : ℕ) :
    (P.tind f).char (g ^ a) = P.char (h ^ (a / d.gcd a)) ^ d.gcd a := by
  let := hf.finiteIndex
  rw [char_tind_cycles _ hf (IndCycles.pow_transitive hd hh hb a)]
  simp

end Param
end OAI.NumberTheory.Langlands
