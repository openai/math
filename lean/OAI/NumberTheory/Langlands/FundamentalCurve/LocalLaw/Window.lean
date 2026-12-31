module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A lattice interface for integrated flags

We need only order, rank, shifts of unit mass and interpolation. This is
a variant of P2's lattice with shifts (`fc:localu:bt`). In our approach
there's no need to assume completeness or work with the CAT(0) metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

/-- Interior interpolation parameters. -/
abbrev Fraction := Set.Ioo (0 : ℝ) 1

/-- Unit-mass lattice with shifts and interpolation, all points bounded
in shift order relative to one another. We include the order-interpolant as
structure. -/
class Window (L : Type*) [Lattice L] [Ranked L] where
  roll : ℝ → L ≃o L
  roll_zero (x) : roll 0 x = x
  roll_roll (a b x) : roll a (roll b x) = roll (a+b) x
  roll_mono ⦃a b⦄ : a ≤ b → ∀ x, roll a x ≤ roll b x
  rk_roll (a x) : rk (roll a x) = rk x + a
  reach (x y : L) : ∃ t, x ≤ roll t y
  blend : Fraction → L → L → L
  blend_self (t x) : blend t x x = x
  blend_mono (t) ⦃x x' y y'⦄ : x ≤ x' → y ≤ y' → blend t x y ≤ blend t x' y'
  blend_roll (t a b x y) :
    blend t (roll a x) (roll b y) =
    roll ((1-t.val) * a + t.val * b) (blend t x y)
  rk_blend (t x y) : rk (blend t x y) = (1-t.val) * rk x + t.val * rk y

export Window (roll roll_zero roll_roll roll_mono rk_roll reach blend blend_self blend_mono
  blend_roll rk_blend)

attribute [simp] roll_zero roll_roll rk_roll blend_self rk_blend

variable {L : Type*} [Lattice L] [Ranked L] [Window L] {x y z : L} {a b : ℝ}

@[simp] theorem gap_roll (a) (x y : L) : gap (roll a x) (roll a y) = gap x y := by
  simp only [gap, ← map_inf, rk_roll, add_sub_add_right_eq_sub]

theorem le_roll_iff : x ≤ roll a y ↔ roll (-a) x ≤ y := by
  rw [← (roll (-a) : L ≃o L).le_iff_le, roll_roll, neg_add_cancel, roll_zero]

theorem roll_le_iff : roll a x ≤ y ↔ x ≤ roll (-a) y := by
  rw [le_roll_iff, neg_neg]

theorem reach_low (x y : L) : ∃ a, roll a x ≤ y := by
  obtain ⟨_, h⟩ := reach x y
  exact ⟨_, le_roll_iff.mp h⟩

theorem le_roll (ha : 0 ≤ a) (x : L) : x ≤ roll a x :=
  (roll_zero x).symm.trans_le (roll_mono ha x)

theorem roll_le (ha : a ≤ 0) (x : L) : roll a x ≤ x :=
  (roll_mono ha x).trans_eq (roll_zero x)

theorem gap_blend_le (t : Fraction) (x y z w : L) :
    gap (blend t x y) (blend t z w) ≤
      (1-t.val) * gap x z + t.val * gap y w := by
  have h : blend t (x ⊓ z) (y ⊓ w) ≤ blend t x y ⊓ blend t z w :=
    le_inf (blend_mono t inf_le_left inf_le_left)
      (blend_mono t inf_le_right inf_le_right)
  have hr := rk_mono h
  rw [rk_blend] at hr
  rw [gap, gap, gap, rk_blend]
  linarith

private theorem pencil_roll (t : Fraction) (x y : L) (s : ℝ) :
    blend t (roll (t.val*s) x) (roll ((t.val-1)*s) y) = blend t x y := by
  rw [blend_roll, show (1-t.val)*(t.val*s) + t.val*((t.val-1)*s) = 0 by ring, roll_zero]

theorem blend_lower (t : Fraction) (x y : L) (s : ℝ) :
    roll (t.val*s) x ⊓ roll ((t.val-1)*s) y ≤ blend t x y := by
  rw [← pencil_roll t x y s]
  exact (blend_self t _).symm.trans_le (blend_mono t inf_le_left inf_le_right)

theorem blend_upper (t : Fraction) (x y : L) (s : ℝ) :
    blend t x y ≤ roll (t.val*s) x ⊔ roll ((t.val-1)*s) y := by
  rw [← pencil_roll t x y s]
  exact (blend_mono t le_sup_left le_sup_right).trans_eq (blend_self t _)


theorem le_of_roll_pos (h : ∀ ε, 0 < ε → x ≤ roll ε y) : x ≤ y := by
  rw [← gap_nonpos, gap_eq, sub_nonpos]
  exact le_of_forall_pos_le_add fun ε hε =>
    (rk_mono (sup_le (h ε hε) (le_roll hε.le y))).trans_eq (rk_roll _ _)

omit [Window L] in
private theorem squeeze_modular {u v A A' B B' : L}
    (ha : A ≤ A') (hb : B' ≤ B)
    (h : A' ⊓ B ≤ v) (h₁ : u ≤ A ⊔ B) (h₂ : u ≤ A' ⊔ v ⊓ B') :
    u ≤ A ⊔ v ⊓ B := by
  refine (le_inf h₁ h₂).trans ?_
  rw [sup_inf_assoc_of_le B (ha.trans le_sup_left), inf_comm B,
    sup_comm A', sup_inf_assoc_of_le _ (inf_le_right.trans hb)]
  exact sup_le_sup le_rfl (sup_le (inf_le_inf le_rfl hb) (le_inf h inf_le_right))

/-- The lower and upper formulas for interpolation squeeze.
We sweep the intersection from right to left, taking small steps.
Modularity is the key. -/
private theorem squeeze (t : Fraction) {u v : L}
    (hu : ∀ s, u ≤ roll (t.val*s) x ⊔ roll ((t.val-1)*s) y)
    (hv : ∀ s, roll (t.val*s) x ⊓ roll ((t.val-1)*s) y ≤ v) :
    u ≤ v := by
  refine le_of_roll_pos fun ε hε => ?_
  obtain ⟨a, ha⟩ := reach u x
  have ht := t.property.1
  have ht' := t.property.2
  let s (n : ℕ) := (a - n * ε)/t.val
  have se n : t.val * s n = a - n * ε :=
    mul_div_cancel₀ _ ht.ne'
  let A (n : ℕ) := roll (t.val * s n) x
  let B (n : ℕ) := roll ((t.val-1)*s n) y
  have aux (n : ℕ) : u ≤ A n ⊔ roll ε v ⊓ B n := by
    induction n with
    | zero =>
      have : u ≤ A 0 := by simpa only [A,se,Nat.cast_zero,zero_mul,sub_zero]
      exact this.trans le_sup_left
    | succ n ih =>
      have hs : t.val*s n = ε + t.val*s (n+1) := by rw [se,se,Nat.cast_add,Nat.cast_one]; ring
      have hd : t.val*s (n+1) ≤ t.val*s n := by linarith only [hs,hε]
      have hm := le_of_mul_le_mul_left hd ht
      have hB := mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr ht'.le)
      refine squeeze_modular (roll_mono hd x) (roll_mono hB y) ?_ (hu _) ih
      change A n ⊓ B (n+1) ≤ _
      calc
        _ ≤ roll ε (A (n+1) ⊓ B (n+1)) := by
          rw [map_inf]
          exact inf_le_inf (by unfold A; rw [roll_roll, ← hs]) (le_roll hε.le _)
        _ ≤ _ := (roll ε).monotone (hv _)
  obtain ⟨b,hb⟩ := reach_low x (roll ε v)
  obtain ⟨n,hn⟩ := exists_nat_gt ((a-b)/ε)
  rw [div_lt_iff₀ hε] at hn
  have hd : t.val * s n ≤ b := by rw [se]; linarith only [hn]
  exact (aux n).trans (sup_le ((roll_mono hd x).trans hb) inf_le_left)

theorem blend_le (t : Fraction) :
    blend t x y ≤ z ↔ ∀ s, roll (t.val*s) x ⊓ roll ((t.val-1)*s) y ≤ z :=
  ⟨fun h s => (blend_lower t x y s).trans h, squeeze t (blend_upper t x y)⟩

theorem le_blend (t : Fraction) :
    z ≤ blend t x y ↔ ∀ s, z ≤ roll (t.val*s) x ⊔ roll ((t.val-1)*s) y :=
  ⟨fun h s => h.trans (blend_upper t x y s), fun h => squeeze t h (blend_lower t x y)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
