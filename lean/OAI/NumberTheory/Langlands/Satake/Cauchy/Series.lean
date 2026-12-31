module

public import OAI.NumberTheory.Langlands.Newton
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The elementary recurrence and alternation

Combinatorics for the unramified integral. We start with a Schur-type
recurrence on partitions (as occurs for Whittaker values). Translate
by the staircase and extend by alternation. This gives recurrences on
the whole positive orthant. In later files we'll use these to derive
bounds and a Cauchy identity, without explicit character formulas.

Our functions are defined on integer vectors for convenience, supported
on nonnegative vectors.
-/

@[expose] public section

noncomputable section

open Finset

namespace OAI.NumberTheory.Langlands.Satake.Cauchy

/-- Integer vectors. -/
abbrev Vec (n : ℕ) := Fin n → ℤ

variable {n : ℕ}

/-- Partition cone. -/
def Part (x : Vec n) : Prop := 0 ≤ x ∧ Antitone x

lemma part_zero : Part (0 : Vec n) :=
  ⟨le_rfl, fun _ _ _ => le_rfl⟩

/-- Indicator vector. -/
def inc (J : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ J then 1 else 0

/-- Total weight. -/
def wt (x : Vec n) : ℤ :=
  ∑ i, x i

/-- Sum over increments in r distinct positions. -/
def up (r : ℕ) (f : Vec n → ℂ) (x : Vec n) : ℂ :=
  ∑ J ∈ univ.powersetCard r, f (x + inc J)

/-- Elementary recurrence on partitions. -/
structure Series (A : Multiset ℂ) (f : Vec n → ℂ) : Prop where
  card : A.card = n
  supp (x) (hx : ¬ Part x) : f x = 0
  recur (x) (hx : Part x) (r : ℕ) (hr : r ≤ n) : up r f x = A.esymm r * f x

lemma wt_add (x y : Vec n) : wt (x+y) = wt x + wt y := by
  simp [wt, sum_add_distrib]

lemma wt_sub (x y : Vec n) : wt (x-y) = wt x - wt y := by
  simp [wt]

lemma wt_inc (J : Finset (Fin n)) : wt (inc J) = J.card := by
  simp [wt, inc]

lemma wt_perm (x : Vec n) (σ : Equiv.Perm (Fin n)) : wt (x ∘ σ) = wt x :=
  Equiv.sum_comp σ _

lemma inc_nn (J : Finset (Fin n)) : 0 ≤ inc J := by
  intro i; by_cases h : i ∈ J <;> simp [inc, h]

lemma inc_empty : inc (∅ : Finset (Fin n)) = 0 := by
  ext; simp [inc]

/-- Staircase. -/
def stair (n : ℕ) : Vec n :=
  fun i => (n:ℤ) - 1 - i.val

def Strict (x : Vec n) : Prop := 0 ≤ x ∧ StrictAnti x

lemma strict_stair (n : ℕ) : Strict (stair n) := by
  constructor
  · intro i
    simp only [Pi.zero_apply, stair]
    omega
  · intro i j h
    simp only [stair]
    omega

lemma Part.strict {x : Vec n} (hx : Part x) : Strict (x + stair n) :=
  ⟨add_nonneg hx.1 (strict_stair n).1,
    fun _ _ h => add_lt_add_of_le_of_lt (hx.2 h.le) ((strict_stair n).2 h)⟩

lemma Strict.part {x : Vec n} (hx : Strict x) : Part (x - stair n) := by
  cases n with
  | zero => exact ⟨fun i => i.elim0, fun {i} => i.elim0⟩
  | succ m =>
    have ha : Antitone (x - stair (m+1)) := by
      rw [Fin.antitone_iff_succ_le]
      intro i
      have := Fin.strictAnti_iff_succ_lt.mp hx.2 i
      simp only [Pi.sub_apply, stair, Fin.val_succ, Fin.val_castSucc]
      omega
    refine ⟨fun i => le_trans ?_ (ha (Fin.le_last i)), ha⟩
    simpa [stair] using hx.1 (Fin.last m)

lemma Strict.big {x : Vec n} (hx : Strict x) (hne : x ≠ stair n) :
    ∃ i, (n:ℤ) ≤ x i := by
  by_contra! h
  apply hne
  apply sub_eq_zero.mp
  apply le_antisymm _ hx.part.1
  cases n with
  | zero => exact fun i => i.elim0
  | succ m =>
    intro i
    refine le_trans (hx.part.2 (Fin.zero_le i)) ?_
    have := h 0
    simp only [Pi.zero_apply, Pi.sub_apply, stair, Fin.val_zero]
    omega

lemma Strict.wt {x : Vec n} (hx : Strict x) : wt (stair n) ≤ wt x :=
  sum_le_sum fun i _ => sub_nonneg.mp (hx.part.1 i)

lemma exists_strict {x : Vec n} (hn : 0 ≤ x) (hi : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), Strict (x ∘ σ) := by
  let y : Fin n → ℤᵒᵈ := x
  exact ⟨Tuple.sort y, fun _ => hn _, Antitone.strictAnti_of_injective
    (Tuple.monotone_sort y) (hi.comp (Tuple.sort y).injective)⟩

def sgn (σ : Equiv.Perm (Fin n)) : ℂ := (σ.sign : ℤ)

lemma norm_sgn (σ : Equiv.Perm (Fin n)) : ‖sgn σ‖ = 1 := by
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [sgn, h]

lemma sgn_ne (σ : Equiv.Perm (Fin n)) : sgn σ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_sgn]; exact one_ne_zero)

/-- Alternating under permutation of inputs. -/
def IsAlt (G : Vec n → ℂ) : Prop :=
  ∀ x (σ : Equiv.Perm (Fin n)), G (x ∘ σ) = sgn σ * G x

lemma IsAlt.vanish {G : Vec n → ℂ} (h : IsAlt G) (x) (hx : ¬ Function.Injective x) :
    G x = 0 := by
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hx
  have e : x ∘ Equiv.swap i j = x := by
    ext k
    by_cases hi : k = i
    · subst k; simp [he]
    by_cases hj : k = j
    · subst k; simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  simpa [e, sgn, Equiv.Perm.sign_swap hne, neg_eq_self] using (h x (Equiv.swap i j)).symm

/-- Alternation. -/
def alt (F : Vec n → ℂ) (x : Vec n) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), sgn σ * F (x ∘ σ)

lemma isAlt_alt (F : Vec n → ℂ) : IsAlt (alt F) := by
  intro x σ
  rw [alt, alt, mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  change _ = sgn σ * (sgn (σ * τ) * _)
  rw [← mul_assoc, show sgn σ * sgn (σ * τ) = sgn τ by
    simp [sgn, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]]
  rfl

lemma inc_perm (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    inc J = inc (σ.finsetCongr J) ∘ σ := by
  ext i; simp [inc]

lemma IsAlt.up {G : Vec n → ℂ} (h : IsAlt G) (r : ℕ) : IsAlt (up r G) := by
  intro x σ
  unfold Cauchy.up
  rw [mul_sum]
  refine sum_equiv σ.finsetCongr (fun J => by simp) ?_
  intro J _
  rw [inc_perm σ J]
  exact h (x + _) σ

/-- Translate by staircase. -/
def tr (f : Vec n → ℂ) (x : Vec n) : ℂ := f (x - stair n)

namespace Series

variable {A : Multiset ℂ} {f : Vec n → ℂ} (h : Series A f)
include h

lemma tr_supp (x : Vec n) (hx : ¬ Strict x) : tr f x = 0 :=
  h.supp _ (fun hp => hx (by simpa using hp.strict))

lemma alt_nn (x : Vec n) (hx : ¬ 0 ≤ x) : alt (tr f) x = 0 := by
  apply sum_eq_zero
  intro σ _
  rw [h.tr_supp, mul_zero]
  exact fun hs => hx fun i => by simpa using hs.1 (σ.symm i)

lemma alt_strict {x} (hx : Strict x) : alt (tr f) x = tr f x := by
  rw [alt, sum_eq_single 1]
  · exact (by simp [sgn])
  · intro σ _ hne
    rw [h.tr_supp, mul_zero]
    intro hs
    have he : x ∘ σ = x ∘ (1 : Equiv.Perm (Fin n)) :=
      Tuple.unique_antitone hs.2.antitone hx.2.antitone
    exact hne (Equiv.ext fun i => hx.2.injective (congrFun he i))
  · simp

lemma tr_up {x : Vec n} (hn : 0 ≤ x) (hi : Function.Injective x) (r : ℕ) (hr : r ≤ n) :
    up r (tr f) x = A.esymm r * tr f x := by
  by_cases hx : Strict x
  · rw [tr, ← h.recur _ hx.part r hr]
    refine sum_congr rfl (fun J _ => ?_)
    rw [tr, add_sub_right_comm]
  · rw [h.tr_supp _ hx, mul_zero]
    apply sum_eq_zero
    intro J _
    refine h.tr_supp _ fun hs => hx ⟨hn, fun i j hij => ?_⟩
    have h1 := hs.2 hij
    have hne := hi.ne hij.ne
    simp only [Pi.add_apply, inc] at h1
    split_ifs at h1 <;> omega

lemma alt_strict_inc {x} (hx : Strict x) (J) :
    alt (tr f) (x + inc J) = tr f (x + inc J) := by
  by_cases hi : Function.Injective (x + inc J)
  · refine h.alt_strict ⟨add_nonneg hx.1 (inc_nn _), fun i j hij => ?_⟩
    refine lt_of_le_of_ne ?_ (hi.ne hij.ne')
    have h1 := hx.2 hij
    simp only [Pi.add_apply, inc]
    split_ifs <;> omega
  · rw [(isAlt_alt _).vanish _ hi, h.tr_supp _ (fun hs => hi hs.2.injective)]

lemma alt_up {x : Vec n} (hn : 0 ≤ x) (r : ℕ) (hr : r ≤ n) :
    up r (alt (tr f)) x = A.esymm r * alt (tr f) x := by
  have ha := isAlt_alt (tr f)
  by_cases hi : Function.Injective x
  · obtain ⟨σ,hs⟩ := exists_strict hn hi
    apply mul_left_cancel₀ (sgn_ne σ)
    rw [← ha.up, mul_left_comm, ← ha, h.alt_strict hs, ← h.tr_up hs.1 hs.2.injective _ hr]
    exact sum_congr rfl fun J _ => h.alt_strict_inc hs J
  · rw [(ha.up _).vanish _ hi, ha.vanish _ hi, mul_zero]

end Series

end OAI.NumberTheory.Langlands.Satake.Cauchy
