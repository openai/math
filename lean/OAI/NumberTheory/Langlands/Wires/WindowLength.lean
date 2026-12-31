module

public import OAI.NumberTheory.Langlands.Wires.Window
public import OAI.NumberTheory.Langlands.Depths.Win.Subadd.WindowSlice
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of window length; fee bounds

In a rich wire system:

* On a fixed window, any nonnegative additive real length is a multiple
  of the designated one. Thus can check equality at a single wire.
* An upper bound for a subadditive fee, Lipschitz on the quotient side,
  follows from checking on arbitrarily short wire windows.

Use `len_ext` and `slice_bound`.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths Win

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
    (W : Wires N C) {w d : ℝ}


variable [W.Rich]

public theorem slice_bound {p : Win C w → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Subadd p)
    (hquot : ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄,
      ShortExactA f g → p Z ≤ p Y + b * len _ X)
    (test : ∀ δ : ℝ, 0 < δ → ∃ d, ∃ h : d ≤ w, 0 < d ∧ d ≤ δ ∧
      ∀ X, p (W.pane h X) ≤ a * len _ (W.pane h X))
    (X : Win C w) :
    p X ≤ a * len _ X := by
  have := W.depthBounded
  refine h.slice (add_nonneg ha hb) (fun δ hδ ↦ ?_) X
  obtain ⟨d, hdw, hd, hdδ, t⟩ := test δ hδ
  refine ⟨d, hd, hdδ, fun Z hk ↦ ?_⟩
  obtain ⟨P, hr⟩ := W.has_rank _ ((len C).profile_nonneg (incl Z) 0)
  obtain ⟨f, hf⟩ := W.pane_cover hdw P hk hr.ge
  have s : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  rw [mul_comm _ d, ← hr, ← max_eq_left hd.le, ← W.len_pane hdw P]
  have t' := t P
  rw [(len _).add s] at t' ⊢
  linarith only [t', hquot s]

private theorem prop_aux {r l r' c : ℝ}
    (hr : 0 ≤ r) (hr' : 0 < r') (hc : 0 ≤ c)
    (bd : ∀ (n m : ℕ), m * r' ≤ n * r → n * r ≤ (m+1:ℕ) * r' →
      m * (c * r') ≤ n * l ∧ n * l ≤ (m+1:ℕ) * (c * r')) :
    l = c * r := by
  by_contra h
  obtain ⟨n, hn⟩ := exists_nat_gt ((c * r') / |l - c * r|)
  have hi : c * r' < |n * (l - c * r)| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))).mp hn
  let m := ⌊(n * r) / r'⌋₊
  have h₁ : m * r' ≤ n * r :=
    (le_div_iff₀ hr').mp (Nat.floor_le
      (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hr) hr'.le))
  have h₂ : n * r ≤ (m+1:ℕ) * r' := by
    rw [Nat.cast_add, Nat.cast_one]
    exact ((div_lt_iff₀ hr').mp (Nat.lt_floor_add_one _)).le
  obtain ⟨h₃, h₄⟩ := bd n m h₁ h₂
  rw [Nat.cast_add, Nat.cast_one] at h₂ h₄
  apply hi.not_ge
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ hc, h₃]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hc, h₄]


variable (ℓ : Length (Win C w) ℝ)

omit [W.Rich] in
private theorem copies (X : N) (n : ℕ) :
    ∃ Y, W.rank Y = n * W.rank X ∧ ℓ (W.panel w Y) = n * ℓ (W.panel w X) := by
  induction n with
  | zero => exact ⟨0, by simp, by rw [ℓ.iso (W.panel w).zeroIso]; simp⟩
  | succ n ih =>
    obtain ⟨Y, hy, hℓ⟩ := ih
    refine ⟨bip Y X, ?_, ?_⟩
    · rw [W.rank_bip, hy, Nat.cast_succ, add_mul, one_mul]
    · rw [ℓ.iso ((W.panel w).bipIso ..), ℓ.bip, hℓ, Nat.cast_succ, add_mul, one_mul]

private theorem compare (X Y : N) (n m : ℕ) (h : n * W.rank X ≤ m * W.rank Y) :
    n * ℓ (W.panel w X) ≤ m * ℓ (W.panel w Y) := by
  obtain ⟨A, ha, hℓ⟩ := copies W ℓ X n
  obtain ⟨B, hb, hℓ'⟩ := copies W ℓ Y m
  rw [← ha, ← hb] at h
  obtain ⟨f, hf⟩ := W.panel_cover B (Y := W.panel w A)
    ((W.profile_eval_le w A 0).trans h)
  rw [← hℓ, ← hℓ']
  exact ℓ.epic_le hf


private theorem halve {a δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    {d : ℝ} (hd : 0 < d) (hdw : d ≤ w) (hn : d ≤ n * δ)
    (e : ∀ X, ℓ (W.pane hdw X) = a * len _ (W.pane hdw X)) :
    ∃ t, ∃ h : t ≤ w, 0 < t ∧ t ≤ δ ∧
      ∀ X, ℓ (W.pane h X) ≤ a * len _ (W.pane h X) := by
  induction n generalizing d with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact (hd.not_ge hn).elim
  | succ n ih =>
    rcases le_or_gt d δ with hs | hs
    · exact ⟨d, hdw, hd, hs, fun X ↦ (e X).le⟩
    have hd' : d/2 ≤ d := by linarith
    refine ih (half_pos hd) (hd'.trans hdw) ?_ ?_
    · rw [Nat.cast_succ] at hn
      cases n with
      | zero => rw [Nat.cast_zero] at hn; linarith
      | succ n =>
        rw [Nat.cast_succ] at hn ⊢
        linarith [mul_nonneg (Nat.cast_nonneg n) hδ.le]
    · intro X
      obtain ⟨j, hj⟩ := W.pane_short hdw hd' hd' (by linarith) X
      specialize e X
      rw [ℓ.add hj, (len _).add hj] at e
      linarith only [e]


public theorem len_ext (hw : 0 < w)
    (P : N) (hP : 0 < W.rank P)
    {a : ℝ} (h : ℓ (W.panel w P) = a * len _ (W.panel w P))
    (X : Win C w) :
    ℓ X = a * len _ X := by
  have fix (Q : N) : len _ (W.panel w Q) = w * W.rank Q :=
    (W.len_pane _ Q).trans (by rw [max_eq_left hw.le])
  rw [fix] at h
  have ha : 0 ≤ a :=
    nonneg_of_mul_nonneg_left ((ℓ.nonneg _).trans_eq h) (mul_pos hw hP)
  rw [← mul_assoc] at h
  have panel (Q) : ℓ (W.panel w Q) = a * len _ (W.panel w Q) := by
    rw [fix, ← mul_assoc]
    refine prop_aux (W.rank_nonneg _) hP (mul_nonneg ha hw.le) ?_
    simp only [← h]
    exact fun n m l u ↦ ⟨compare W ℓ _ _ _ _ l, compare W ℓ _ _ _ _ u⟩
  have upper (Y) : ℓ Y ≤ a * len _ Y := by
    refine W.slice_bound ha (le_refl 0) (fun _ _ _ _ _ s ↦ (ℓ.add s).le) ?_ ?_ Y
    · intro _ _ _ _ _ s
      rw [zero_mul, add_zero]
      exact ℓ.epic_le s.epic
    · intro δ hδ
      obtain ⟨n, hn⟩ := exists_nat_gt (w / δ)
      exact halve W ℓ hδ n hw le_rfl ((div_lt_iff₀ hδ).mp hn).le panel
  refine (upper X).antisymm ?_
  obtain ⟨Q, p, hp⟩ := W.panel_covers w X
  have s : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  specialize panel Q
  rw [ℓ.add s, (len _).add s] at panel
  linarith only [panel, upper p.ker.obj]

end OAI.NumberTheory.Langlands.Wires
