module

public import OAI.NumberTheory.RankCircuits.Modular.Approx
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S X Y : Type} {L : Layout S X} {M : Layout S Y}

namespace Digits

abbrev Index (k : ℕ) := Fin (2*k+1)

lemma signed {n : ℕ} {a : ℤ} (h : |a| ≤ 2^n) :
    ∃ z : Fin (n+1) → ℤ, (∀ i, |z i| ≤ 1) ∧ a = ∑ i, (2^i.val : ℤ) * z i := by
  induction n generalizing a with
  | zero => exact ⟨fun _ => a, fun _ => by simpa using h, by simp⟩
  | succ n ih =>
    rw [abs_le, pow_succ] at h
    obtain ⟨z,b,e⟩ := ih (a := a / 2) (abs_le.mpr (by omega))
    refine ⟨Fin.cases (a % 2) z, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact abs_le.mpr (show -(1 : ℤ) ≤ a % 2 ∧ a % 2 ≤ 1 by omega)
      | succ i => exact b i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, one_mul, pow_succ', mul_assoc, ← Finset.mul_sum, ← e]
    omega

lemma split (k : ℕ) :
    ∃ z : ℚ → Index k → ℤ, ∀ x, Small k x →
      (∀ i, |z x i| ≤ 1) ∧ x = ∑ i, (2:ℚ)^((i.val:ℤ)-k) * z x i := by
  classical
  apply Classical.axiomOfChoice (r := fun x (z : Index k → ℤ) => Small k x →
    (∀ i, |z i| ≤ 1) ∧ x = ∑ i, (2:ℚ)^((i.val:ℤ)-k) * z i)
  intro x
  by_cases hx : Small k x
  · obtain ⟨b,a,e⟩ := hx
    have h : |(a : ℚ)| ≤ 2 ^ (2*k) := by
      rw [← e, abs_mul, abs_of_pos (by positivity : (0:ℚ) < 2^k), two_mul, pow_add]
      exact mul_le_mul_of_nonneg_right b (by positivity)
    obtain ⟨z,hz,ez⟩ := signed (a := a) (n := 2*k) (by exact_mod_cast h)
    refine ⟨z,fun _ => ⟨hz,?_⟩⟩
    simp only [zpow_sub₀ (NeZero.ne (2:ℚ)), zpow_natCast, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [eq_div_iff (by positivity), e, ez]
    simp
  · exact ⟨0, fun h => (hx h).elim⟩

end Digits

variable [Fintype S]

def TritPure (L : Layout S X) (f : X → ℤ) : Prop :=
  ∃ g : S → X → ℤ, (∀ s, L.At s (g s)) ∧
    (∀ s x, |g s x| ≤ 1) ∧ ∀ x, f x = ∏ s, g s x

lemma TritPure.abs {f : X → ℤ} (h : TritPure L f) (x : X) : |f x| ≤ 1 := by
  obtain ⟨g,_,b,e⟩ := h
  rw [e, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun s _ => b s x)

lemma TritPure.pure {f : X → ℤ} (h : TritPure L f) : L.Pure f := by
  obtain ⟨g,loc,_,e⟩ := h
  rw [funext e]
  exact Layout.pure_prod fun s _ => (loc s).pure

namespace Digits

private lemma zprod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2:ℚ)^f i = (2:ℚ)^(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by decide : (2:ℚ) ≠ 0)]

def exp {k : ℕ} (i : S → Index k) : ℤ :=
  ∑ s, (((i s).val:ℤ) - (k:ℤ))

lemma exp_abs {k : ℕ} (i : S → Index k) : |exp i| ≤ (k * Fintype.card S : ℕ) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Nat.cast_mul, mul_comm (k:ℤ), ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  have : (i s).val < 2*k+1 := (i s).isLt
  exact abs_le.mpr (by omega)

lemma split_pure [DecidableEq S] {k : ℕ} {f : X → ℚ} (h : Pure k L f) :
    ∃ z : (S → Index k) → X → ℤ, (∀ i, TritPure L (z i)) ∧
      ∀ x, f x = ∑ i, (2:ℚ)^(exp i) * z i x := by
  classical
  obtain ⟨g,loc,sm,e⟩ := Pure.iff.mp h
  obtain ⟨Z,hZ⟩ := split k
  have eq s x := hZ _ (sm s x)
  refine ⟨fun i x => ∏ s, Z (g s x) (i s), ?_, ?_⟩
  · exact fun i => ⟨_, fun s => (loc s).then_apply (fun a => Z a (i s)),
      fun s x => (eq s x).1 _, fun _ => rfl⟩
  · intro x
    rw [e, Finset.prod_congr rfl (fun s _ => (eq s x).2), Fintype.prod_sum]
    simp only [Finset.prod_mul_distrib, Int.cast_prod, zprod, exp]

end Digits

variable [Fintype Y]

/-- `t` is a trit-local restriction of `u`. -/
def TritRes (M : Layout S Y) (u : Y → ℤ) (L : Layout S X) (t : X → ℤ) : Prop :=
  ∃ f : X × Y → ℤ, TritPure (L.prod M) f ∧ ∀ x, t x = ∑ y, f (x,y) * u y

variable {t : X → ℤ} {u : Y → ℤ}

lemma TritRes.res (h : TritRes M u L t) : M.Res u L t := by
  obtain ⟨f,p,e⟩ := h
  rw [funext (fun x => (e x).trans (Finset.sum_congr rfl (fun y _ => mul_comm ..)))]
  have sw : (M.prod L).Local (L.prod M) Prod.swap := fun _ _ _ h => ⟨h.2,h.1⟩
  exact Layout.res_kernel u (p.pure.pull sw)

lemma TritRes.abs (h : TritRes M u L t) {c : ℤ} (hu : ∀ y, |u y| ≤ c) (x) :
    |t x| ≤ Fintype.card Y * c := by
  obtain ⟨f,p,e⟩ := h
  rw [e, ← nsmul_eq_mul, ← Finset.card_univ]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_card_nsmul _ _ _ fun y _ => ?_
  rw [abs_mul]
  exact (mul_le_mul (p.abs _) (hu _) (abs_nonneg _) zero_le_one).trans (one_mul _).le

lemma Mixture.split_res {k r : ℕ} {f : X × Y → ℚ}
    (h : Mixture k r (L.prod M) f) (u : Y → ℤ) :
    ∃ (I : Type) (_ : Fintype I) (z : I → X → ℤ) (e : I → ℤ),
      Fintype.card I ≤ 2^r * (2*k+1)^Fintype.card S ∧
      (∀ i, |e i| ≤ (k * Fintype.card S : ℕ)) ∧ (∀ i, TritRes M u L (z i)) ∧
      ∀ x, applyK f (fun y => u y) x = ∑ i, (2:ℚ)^e i * z i x := by
  classical
  obtain ⟨J,_,g,c,p,e⟩ := h
  choose Z q eq using fun j => Digits.split_pure (p j)
  refine ⟨J × (S → Digits.Index k), inferInstance,
    fun i x => ∑ y, Z i.1 i.2 (x,y) * u y, fun i => Digits.exp i.2,
    ?_, fun i => Digits.exp_abs _, fun i => ⟨_, q i.1 i.2, fun _ => rfl⟩, ?_⟩
  · simpa [Digits.Index] using Nat.mul_le_mul_right ((2*k+1)^Fintype.card S) c
  · intro x
    rw [applyK_eq]
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e, eq, Finset.sum_mul, mul_assoc, Fintype.sum_prod_type]

end OAI.NumberTheory.RankCircuits.Modular
