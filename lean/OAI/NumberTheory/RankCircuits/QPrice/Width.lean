module

public import OAI.NumberTheory.RankCircuits.QPrice.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

section
variable {I : Type} [Finite I] (a : I → S) (X Y : Type) [Nonempty X] [Nonempty Y]

lemma shared_nonneg [Finite X] :
    0 ≤ p.val (Layout.shared a X) (shared I X K) := by
  simpa [shared, logBot, scaleBot] using p.entry_le_val (Layout.shared a X) (shared I X K)
    (fun _ => Classical.arbitrary X)

lemma shared_real [Finite X] :
    p.val (Layout.shared a X) (shared I X K) =
      ↑(p.real (Layout.shared a X) (shared I X K)) := by
  apply p.val_eq_real
  exact mt p.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (shared_nonneg p a X))

variable [Fintype X] [Fintype Y]

private lemma compr (m n : ℕ)
    (h : ↑m * Real.log (Fintype.card X) ≤ ↑n * Real.log (Fintype.card Y)) :
    ↑m * p.real (Layout.shared a X) (shared I X K) ≤
      ↑n * p.real (Layout.shared a Y) (shared I Y K) := by
  classical
  rw [← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  obtain ⟨e⟩ : Nonempty ((Fin m → X) ↪ (Fin n → Y)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
    WithBot.coe_nsmul, ← shared_real, ← shared_real, ← p.val_tpow, ← p.val_tpow]
  let f (x : Fin m → I → X) j i := e (fun k => x k i) j
  refine p.val_le_of_pull (f := f) ?_ ?_ ?_
  · intro s x y h j i he
    exact congrFun (congrArg e (funext (fun k => h k i he))) j
  · intro x y h
    exact funext fun k => funext fun i => congrFun (e.injective (funext fun j =>
      congrFun (congrFun h j) i)) k
  · intro x
    simp only [tpow_apply, shared, Finset.prod_boole, Finset.mem_univ, forall_true_left]
    exact if_congr
      ⟨fun h j i i' => congrFun (congrArg e (funext (fun k => h k i i'))) j,
       fun h k i i' => congrFun (e.injective (funext (fun j => h j i i'))) k⟩ rfl rfl

private lemma lin {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hb : 0 ≤ b)
    (h : ∀ m n : ℕ, m*x ≤ n*y → m*a ≤ n*b)
    (h' : ∀ n m : ℕ, n*y ≤ m*x → n*b ≤ m*a) :
    a = b / y * x := by
  by_contra hn
  obtain ⟨m,hm⟩ := exists_nat_gt (b / |a - b / y * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
    ← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), ← abs_mul] at hm
  let n := ⌊(m : ℝ) * x / y⌋₊
  have lo : ↑n ≤ (m : ℝ) * x / y := Nat.floor_le (by positivity)
  have hi : (m : ℝ) * x / y ≤ ↑n.succ := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have l := h' n m ((le_div_iff₀ hy).mp lo)
  have u := h m n.succ ((div_le_iff₀ hy).mp hi)
  rw [Nat.cast_succ] at u hi
  apply not_le_of_gt hm
  rw [abs_le]
  rw [div_eq_mul_inv] at hi lo ⊢
  constructor
  · linarith only [l, mul_le_mul_of_nonneg_right hi hb]
  · linarith only [u, mul_le_mul_of_nonneg_right lo hb]

end

lemma width_nonneg (s : Finset S) : 0 ≤ p.width s := by
  have h := p.shared_nonneg (Subtype.val : s → S) Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact div_nonneg h (Real.log_pos one_lt_two).le

lemma width_empty : p.width ∅ = 0 := by
  let a := (Subtype.val : (∅ : Finset S) → S)
  have e := p.shared_real a Bool
  have h : shared (∅ : Finset S) Bool K = fun _ => 1 :=
    funext fun _ => ite_eq_left (fun i => isEmptyElim i)
  rw [h, p.val_one, ← WithBot.coe_zero] at e
  rw [width, h, ← WithBot.coe_eq_coe.mp e, zero_div]

lemma val_shared (s : Finset S) (X : Type) [Fintype X] [Nonempty X] :
    p.val (Layout.shared (Subtype.val : s → S) X) (shared s X K) =
      ↑(p.width s * Real.log (Fintype.card X)) := by
  let a := (Subtype.val : s → S)
  rw [shared_real, width]
  have h := shared_nonneg p a Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact congrArg _ (lin
    (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X))))
    (Real.log_pos one_lt_two) h
    (by simpa using compr p a X Bool) (by simpa using compr p a Bool X))

end OAI.NumberTheory.RankCircuits.QPrice
