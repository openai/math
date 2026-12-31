module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Cleaning
import OAI.NumberTheory.Langlands.Tower.AinfOps
import OAI.NumberTheory.Langlands.Witt.Laurent.DigitTerm

/-!
# Trimming the negative digits

If we control a section at a wider gauge, the trimmed part becomes
very small. Laurent digits can vary analytically here.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands Langlands

open FF Langlands.Witt

variable {p : ℕ} [Fact p.Prime]

@[expose] public def trim (x : LInt p) : AinfC p :=
  (WittVector.exists_digit (fun i : ℕ => x.digit i)).choose

lemma trim_digit (x : LInt p) (i : ℕ) : (trim x).digit i = x.digit i :=
  (WittVector.exists_digit (fun i : ℕ => x.digit i)).choose_spec i

public lemma Digits.trim {S : Set (Cp p)} {T : Tower (Cp p) S}
    {z : T.X → LInt p} (h : Digits T z) :
    T.AinfFn (fun x => trim (z x)) := by
  apply Tower.AinfFn.of_digit
  intro i
  simp_rw [trim_digit]
  exact h _

lemma trim_of_digit (x : LInt p) (i : ℤ) :
    (Laurent.of (trim x)).digit i = if 0 ≤ i then x.digit i else 0 := by
  split
  · rw [← Int.toNat_of_nonneg ‹0 ≤ i›, Laurent.digit_of_nat, trim_digit]
  · rw [Laurent.digit_of_neg _ (by omega)]

variable [Theory] [WittData] {s : Stage} {a : Side} {r : ℝ}

public lemma rep_trim (hr : 0 < r) (h : s.b+1 ≤ σ p s a / r) {x : LInt p}
    (hx : G r (liftInt x) 1) : Rep s a (trim x) (liftInt x) := by
  apply G.symm
  rw [G, liftInt, chip, ← B.ofLaurent_of, ← map_sub,
    B.gauss_ofLaurent_le_iff (Region.mem_allPlus.mpr (σ_pos _ _))]
  rw [G, liftInt, B.gauss_ofLaurent_le_iff (Region.mem_allPlus.mpr hr)] at hx
  intro i
  rw [Laurent.digit_sub_mask _ (trim_of_digit x)]
  split
  · rw [norm_zero, Real.zero_rpow (σ_pos _ _).ne', mul_zero]
    exact pRad_nonneg ..
  let k := σ p s a / r
  have hk : 1 ≤ k := (le_add_of_nonneg_left (Nat.cast_nonneg s.b)).trans h
  have hp : 1 ≤ (p : ℝ)^(-i) :=
    one_le_zpow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)
  calc
    _ ≤ ((p : ℝ)^(-i) * ‖x.digit i‖ ^ r) ^ k := by
      rw [Real.mul_rpow (zero_le_one.trans hp) (by positivity),
        ← Real.rpow_mul (norm_nonneg _), show r*k = σ p s a by
          rw [mul_comm]; exact div_mul_cancel₀ _ hr.ne']
      exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hp hk) (by positivity)
    _ ≤ pRad p 1 ^ k := Real.rpow_le_rpow (by positivity) (hx i) (zero_le_one.trans hk)
    _ ≤ _ := by rw [← pRad_mul, pRad_le_pRad, one_mul]; exact h

public lemma exists_rep (hr : 0 < r) (h : s.b+1 ≤ σ p s a / r)
    {x : Plus p} (hx : G r x 1) : ∃ z, Rep s a z x := by
  have hb : (1 : ℝ) ≤ s.b+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨_, hy, ⟨y,rfl⟩⟩ := mem_closure_iff.mp (B.denseRange_ofLaurent trivial x)
    {z | B.gauss r (z-x) < pRad p (s.b+1)}
    (isOpen_lt ((B.continuous_gauss r).comp (continuous_id.sub continuous_const))
      continuous_const)
    (by simpa using pRad_pos p (s.b+1))
  have hy' : G r (liftInt y - x) (s.b+1) := le_of_lt hy
  have hyy := (hy'.mono hb).add hx
  rw [sub_add_cancel] at hyy
  exact ⟨trim y, G.trans (rep_trim hr h hyy)
    (hy'.move hr (by simpa using (le_div_iff₀ hr).mp (hb.trans h)))⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
