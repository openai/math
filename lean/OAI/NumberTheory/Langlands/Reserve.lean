module

public import OAI.NumberTheory.Langlands.UFrame.StorageUltra

/-!
# Plentiful battery slots

Countably many disjoint copies of an entire store as banks. In
addition, post countably-incomplete ultraproduct (as for Era-store),
continuum many. Combine with `DirectedStore`, `Store.Bank.sdiff`:
one can extract continuum sub-banks, disjoint and avoiding any
countably many tiny supports.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open Filter

namespace Store

/-- Disjoint copies (in particular disjoint banks). Stated at the top;
Compose on the left with any move into a given bank. -/
def Reserves (S : Store) (ι : Type*) : Prop :=
  ∃ m : ι → S.Move, Pairwise fun i j => Disjoint (S.act (m i) ⊤) (S.act (m j) ⊤)

theorem reserves_nat (S : Store) : S.Reserves ℕ := by
  obtain ⟨a, b, h⟩ := S.split
  refine ⟨fun i => a ^ i * b, fun i j hij => ?_⟩
  dsimp only
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact (hij rfl).elim
    | succ j =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc, mul_act]
      exact h.symm.mono_right (S.act_le a _)
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc, mul_act]
      exact h.mono_left (S.act_le a _)
    | succ j =>
      rw [pow_succ', mul_assoc, mul_act, pow_succ', mul_assoc, mul_act S a]
      exact S.act_disjoint a (ih _ fun e => hij (congrArg _ e))

theorem Reserves.split {S : Store} {ι : Type*} (h : S.Reserves ι)
    {b} (hb : S.Bank b) :
    ∃ r : ι → S.Region, (∀ i, S.Bank (r i)) ∧ (∀ i, r i ≤ b) ∧
      Pairwise fun i j => Disjoint (r i) (r j) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨a, ha⟩ := hb
  exact ⟨_, fun i => (S.bank_top.act (m i)).act a, fun _ => (S.act_le _ _).trans ha,
    fun _ _ hij => S.act_disjoint a (hm hij)⟩

end Store

theorem UFrame.store_reserves {I : Type*} (U : UFrame I) [U.CI] (S : I → Store) :
    (U.store S).Reserves (ℕ → ℕ) := by
  obtain ⟨d, hd⟩ := CI.exists_tendsto U
  choose m hm using fun i => (S i).reserves_nat
  choose e he using fun n => Countable.exists_injective_nat (Fin n → ℕ)
  let c (i : I) (f : ℕ → ℕ) : ℕ := e (d i) (fun k => f k)
  refine ⟨fun f => U.cls fun i => m i (c i f), fun f g hfg => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, f n ≠ g n := not_forall.mp (mt funext hfg)
  ultra
  refine (hd.eventually (eventually_gt_atTop n)).mono fun i hi => hm i ?_
  intro h
  exact hn (congrFun (he (d i) h) ⟨n, hi⟩)

end OAI.NumberTheory.Langlands
