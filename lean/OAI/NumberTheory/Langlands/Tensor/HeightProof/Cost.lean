module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Defs
public import OAI.NumberTheory.Langlands.HeightLocal
import OAI.NumberTheory.Langlands.Tensor.TopologyContinuity

/-! Side arithmetic. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical


variable {K α β ι : Type} [Field K] [NumberField K]
  {S : Stage K} {s : Side} {a b : ℝ} {t : α → K}

theorem Cost.mono (h : Cost S s t a) (le : a ≤ b) : Cost S s t b :=
  fun v hv => (h v hv).trans (WithBot.coe_le_coe.mpr (by split <;> simp [le]))

variable [Finite α] [Finite β]

theorem Cost.zero : Cost S s (0 : α → K) a := by intro v _; simp

theorem vec_neg (v : Place K) (t : α → K) : v.tariff.vec (-t) = v.tariff.vec t := by
  simp only [Tariff.vec_eq, Pi.neg_apply, Tariff.charge_neg]

theorem Cost.neg (h : Cost S s t a) : Cost S s (-t) a := by
  intro v hv
  rw [vec_neg]
  exact h v hv

theorem Cost.equiv {u : β → K} (h : Cost S s t a)
    (e : β ≃ α) (he : ∀ i, t (e i) = u i) : Cost S s u a := by
  intro v hv
  rw [v.tariff.vec_equiv e he]
  exact h v hv

theorem Cost.prod {u : β → K} (h : Cost S s t a) (k : Cost S s u b) :
    Cost S s (outer t u) (a+b) := by
  intro v hv
  rw [Tariff.vec_outer]
  refine (add_le_add (h v hv) (k v hv)).trans ?_
  split <;> simp

theorem Cost.pi [Fintype ι] {u : ι → α → K} {b : ι → ℝ}
    (h : ∀ i, Cost S s (u i) (b i)) :
    Cost S s (tpi u) (∑ i, b i) := by
  intro v hv
  rw [Tariff.vec_pi]
  refine (Finset.sum_le_sum fun i _ => h i v hv).trans ?_
  split <;> simp

theorem Cost.pow (h : Cost S s t a) (n : ℕ) :
    Cost S s (tpow t n) (n*a) := by
  simpa [tpow] using Cost.pi (fun _ : Fin n => h)

theorem log_card_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  cases n
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)

theorem vec_sum [Fintype ι] {v : Place K} {t : ι → α → K}
    (h : ∀ i, v.tariff.vec (t i) ≤ a) :
    v.tariff.vec (∑ i, t i) ≤ ↑(a + if side v = .fin then 0 else Real.log (Fintype.card ι)) := by
  have w := v.tariff.side_nonneg
  refine (v.tariff.vec_sum t).trans ((soft_le (add_nonneg w w) h).trans ?_)
  rw [← WithBot.coe_add, Nat.card_eq_fintype_card]
  cases v <;> norm_num [side, Place.tariff, Place.tariffAt, Tariff.side]

theorem vec_sum' [Fintype ι] {v : Place K} {t : ι → α → K}
    (h : ∀ i, v.tariff.vec (t i) ≤ a) :
    v.tariff.vec (∑ i, t i) ≤ ↑(a + Real.log (Fintype.card ι)) :=
  (vec_sum h).trans (WithBot.coe_le_coe.mpr (by split <;> simp [log_card_nonneg]))

theorem Cost.sum [Fintype ι] {t : ι → α → K}
    (h : ∀ i, Cost S s (t i) a) :
    Cost S s (∑ i, t i) (a + Real.log (Fintype.card ι)) := by
  intro v hv
  refine (vec_sum (fun i => h i v hv)).trans (WithBot.coe_le_coe.mpr ?_)
  cases v with
  | finite => simp [side]; split <;> simp [log_card_nonneg]
  | infinite => simp [side, S.arch]

theorem Cost.sub {u : α → K} (h : Cost S s t a) (k : Cost S s u a) :
    Cost S s (t-u) (a + Real.log 2) := by
  have : ∀ i, Cost S s (![t,-u] i) a := by
    intro i; fin_cases i
    · exact h
    · exact k.neg
  simpa [sub_eq_add_neg] using Cost.sum this

end OAI.NumberTheory.Langlands.Tensor.HeightProof
