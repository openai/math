module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Menu
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Lower

/-! A direct sum of challenge wires.
Its price forces control of every individual gap. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


open _root_.NumberField

variable {X K : Type} [Field K] [NumberField K] {S : Stage K}

theorem cost_ones {α : Type} [Fintype α] [Nonempty α] (s) :
    Cost S s (fun _ : α => 1) (Real.log (Fintype.card α)) := by
  intro v _
  rw [v.tariff.vec_eq, soft_const v.tariff.side_nonneg, v.tariff.charge_one,
    zero_add, WithBot.coe_le_coe,Nat.card_eq_fintype_card]
  have h := log_card_nonneg (Fintype.card α)
  cases v with
  | finite v =>
    have : (Place.finite v).tariff.side = 0 := rfl
    rw [this,zero_mul]
    split; exact h; exact le_rfl
  | infinite v =>
    rw [ite_eq_left (S.arch v)]
    exact mul_le_of_le_one_left h (by norm_num [Place.tariff, Place.tariffAt, Tariff.side])

variable [Fintype X] [Nonempty X] {I : Type} {σ : I → Price X K} {l : ℝ}

theorem scaffold (S : Stage K) (f : X → X) (n : ℕ)
    (law : ∀ i, (σ i).Law .trivial)
    (A : I → ℝ) (cap : ∀ i x, (σ i).gap .trivial x (f x) ≤ A i)
    (hn : Real.log (Fintype.card X) ≤ n)
    (hw : ∀ i, (σ i).width .trivial univ * Real.log (Fintype.card X) ≤ n)
    (small : l ≤ 1) :
    ∃ d : Test X K, d ≠ 0 ∧
      (∀ p : Price X K, p.Law .trivial → ∀ x,
        p.gap .trivial x (f x) * (n * Real.log 2) ≤ value p d) ∧
      Menu S σ l d (fun i => n * (A i + 3)) := by
  have : Nonempty (Σ _ : X, Fin (2^n)) := ⟨⟨Classical.ofNonempty,0⟩⟩
  let G (x) : Format X (Fin (2^n)) := .diag {x, f x} (insert_nonempty ..)
  have supp x : (G x).On univ := (G x).on_support.mono (subset_univ _)
  let F := Format.direct univ univ_nonempty G supp
  have eq (p : Price X K) (hp : p.Law .trivial) :
      p.eval F (fun _ => 1) = soft (p.width .trivial univ)
        (fun x => ↑(p.gap .trivial x (f x) * (n * Real.log 2))) := by
    rw [hp.direct _ _ G supp (fun _ _ => 1)]
    simp [G,hp.diag_one, Price.gap, Nat.card_eq_fintype_card]
  refine ⟨Test.mk F (fun _ => 1), Test.mk_eq_zero.not.mpr (by exact one_ne_zero), ?_, ?_⟩
  · intro p hp x
    rw [← WithBot.coe_le_coe, ← eval_eq hp (by exact one_ne_zero), eq p hp]
    exact le_soft _ (fun x => ↑(p.gap .trivial x (f x) * (n * Real.log 2))) x
  have log : n * Real.log 2 ≤ n := mul_le_of_le_one_right (by positivity) ln_le
  have cost s : Cost S s (fun _ : (Σ _ : X, Fin (2^n)) => 1) (2*n) := by
    apply (cost_ones s).mono
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,sum_const,card_univ,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith only [log,hn]
  apply menu_atomic law cost
  intro i
  rw [eq _ (law i)]
  have term x : (σ i).gap .trivial x (f x) * (n*Real.log 2) ≤ A i * n :=
    (mul_le_mul_of_nonneg_left log ((law i).gap_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right (cap i x) (by positivity))
  apply le_trans (add_le_add (soft_le ((law i).width_nonneg _)
    (fun x => WithBot.coe_le_coe.mpr (term x))) le_rfl)
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe, Nat.card_eq_fintype_card]
  linarith only [hw i, mul_le_of_le_one_left (show 0 ≤ 2*(n:ℝ) by positivity) small]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
