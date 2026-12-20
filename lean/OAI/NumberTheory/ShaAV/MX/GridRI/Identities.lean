module

public import OAI.NumberTheory.ShaAV.MX.ConeInf
public import OAI.NumberTheory.ShaAV.MX.GridRI.Tests

/-!
# Separator identities
-/

public section
noncomputable section

namespace SAV.MX.GridRI

open Cone

variable (X : AV) [X.Standard] {R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]

lemma contract_coord (L : X.ι → ℂ) (p q : X.Inf R) (r s : R) (i : X.ι) :
    contract X L (r • p.coord) (s • q.coord) i =
      (r * s)^2 * (p.para q * (p + q).coord i) * dot X L (p - q).coord := by
  rw [← dot_smul, contract]
  congr 1
  funext j
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, pair_smul, pair_coord]

lemma contract_diag {L : X.ι → ℂ} (h : L ⬝ᵥ X.coord 0 = 1)
    (p : X.Inf R) (r : R) :
    contract X L (r • p.coord) (r • p.coord) = step X (r • p.coord) := by
  funext i
  rw [contract_coord, sub_self, ← PV.Inf.lift_zero, dot_lift, h, map_one, mul_one,
    p.para_self, ← pow_two, ← pow_mul, step_smul, step_coord, two_smul]
  rfl

variable (l : ℕ) (b : X.ι → ℂ)

lemma factor_diag {L : X.ι → ℂ} (h : L ⬝ᵥ X.coord 0 = 1)
    (k : Fin l) (p : X.Inf R) :
    factor X b L k p.coord p.coord = dot X b (iter X l p.coord) ^ 2 := by
  rw [factor, iter_coord, contract_diag X h, ← iter_coord, ← iter_succ,
    ← iter_add, Nat.sub_add_cancel k.isLt]

lemma factor_zero {L : X.ι → ℂ} {t : X} (h : L ⬝ᵥ X.coord t = 0)
    (k : Fin l) (p q : X.Inf R) (hit : (2 ^ k.val : ℕ) • (p - q) = X.lift t) :
    factor X b L k p.coord q.coord = 0 := by
  have : contract X L (iter X k.val p.coord) (iter X k.val q.coord) = 0 := by
    funext i
    rw [iter_coord, iter_coord, contract_coord, ← smul_sub, hit, dot_lift,
      h, map_zero, mul_zero, Pi.zero_apply]
  rw [factor, this, iter_all_zero, dot_zero, zero_pow (by decide : 2 ≠ 0)]

variable {K : OAI.NumberTheory.ShaFiniteness.Amb}

omit [X.Standard] in
private lemma hit (hX : X.Defined K)
    {x : X} (hx : x ≠ 0) (hr : X.Rat K x) (hz : (2 ^ l : ℕ) • x = 0) :
    ∃ (k : Fin l) (t : Tests X K), (2 ^ k.val : ℕ) • x = t.val := by
  induction l with
  | zero => exact (hx (by simpa using hz)).elim
  | succ l ih =>
    by_cases h : (2 ^ l : ℕ) • x = 0
    · obtain ⟨k, t, e⟩ := ih h
      exact ⟨k.castSucc, t, e⟩
    · rw [pow_succ', mul_smul] at hz
      exact ⟨Fin.last _, ⟨_, h, hz, hX.rat_nsmul _ hr⟩, rfl⟩

variable [Fintype (Tests X K)] {L : Tests X K → X.ι → ℂ}

lemma separator_diag (hL : ∀ t, L t ⬝ᵥ X.coord 0 = 1) (p : X.Inf R) :
    separator X l b L p.coord p.coord =
      (dot X b (iter X l p.coord) ^ 2) ^ Fintype.card (Fin l × Tests X K) := by
  simp only [separator, factor_diag X l b (hL _), Finset.prod_const, Finset.card_univ]

lemma separator_zero (hX : X.Defined K)
    (hL : ∀ t, L t ⬝ᵥ X.coord t.val = 0)
    {x : X} (hx : x ≠ 0) (hr : X.Rat K x) (hz : (2 ^ l : ℕ) • x = 0)
    (p q : X.Inf R) (hpq : p - q = X.lift x) :
    separator X l b L p.coord q.coord = 0 := by
  obtain ⟨k, t, e⟩ := hit X l hX hx hr hz
  refine Finset.prod_eq_zero (Finset.mem_univ (k,t)) (factor_zero X l b (hL t) k p q ?_)
  rw [hpq, ← PV.Inf.lift_nsmul, e]

end SAV.MX.GridRI
