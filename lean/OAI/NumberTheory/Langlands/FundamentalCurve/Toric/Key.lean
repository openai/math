module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor

/-!
# Key calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


variable {s : Spin}
variable (v w : Fin s.d → ℤ) (a b : s.posn)

lemma key_mul : key v (a*b) = key v a * key v b := by
  simp [key,mul_zpow,Finset.prod_mul_distrib]

lemma key_one : key (s:=s) v 1 = 1 := by
  simp [key]

lemma key_inv : key v (a⁻¹) = (key v a)⁻¹ := by
  simp [key, Finset.prod_inv_distrib]

lemma key_add : key (v+w) a = key v a * key w a := by
  simp [key,zpow_add,Finset.prod_mul_distrib]

lemma key_sub : key (v-w) a = key v a / key w a := by
  simp [key,zpow_sub,div_eq_mul_inv, Finset.prod_mul_distrib]

lemma key_zsmul (k : ℤ) : key (k • v) a = key v a ^ k := by
  simp only [key, Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul,
    Finset.prod_zpow]

lemma key_nsmul (k : ℕ) : key (k • v) a = key v a ^ k := by
  simpa using key_zsmul v a k

lemma map_key (e : MulAut (Grid s)) :
    e (key v a) = key (s:=s) v (fun j => e (a j)) := by
  simp [key,map_prod]


namespace sameRow
variable {d k : ℕ} {a b c : Digits d k}

lemma refl (a : Digits d k) : sameRow a a := ⟨MulEquiv.refl _,rfl⟩

lemma symm : sameRow a b → sameRow b a := by
  rintro ⟨e,rfl⟩
  exact ⟨e.symm, funext fun j => (e.symm_apply_apply _).symm⟩

lemma trans : sameRow a b → sameRow b c → sameRow a c := by
  rintro ⟨e,rfl⟩ ⟨f,rfl⟩
  exact ⟨e.trans f,rfl⟩

def rep (a : Digits d k) : Digits d k := Classical.epsilon (sameRow · a)

lemma rep_rel (a : Digits d k) : sameRow (rep a) a :=
  Classical.epsilon_spec (show ∃ x, sameRow x a from ⟨a,refl _⟩)

lemma rep_eq (h : sameRow a b) : rep a = rep b := by
  rw [rep, rep, show (sameRow · a) = (sameRow · b) from
    funext fun _ => propext ⟨fun g => g.trans h,fun g => g.trans h.symm⟩]
end sameRow

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
