module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console
public import OAI.NumberTheory.Langlands.Recording.Read
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console.ConsolePlay
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console.ConsoleSize
import Mathlib.Tactic.Linarith

/-! # Dyadic PP test from per-row buttons and common layouts -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}


open Recording
namespace Console

variable {I : Type} [Fintype J] {M : J → Layout B}

omit [Abel D] [Measured D] in
private lemma tiny {X Y : I → D} (p : ∀ i, Mor (X i) (Y i)) {N : ℕ} (n : 1 ≤ N) :
    Room.RectSum ⟨X,fun _ => B⟩ ⟨Y,fun _ => B⟩ (fun i _ => p i ▷ₐ B) N := by
  refine ⟨Unit,inferInstance,fun _ => p, fun _ _ => aid B,by simpa,?_⟩
  rw [Fintype.sum_unique]

omit [Abel D] [Measured D] in
private lemma panel_dy {X : I → D} (c : (i : I) → Console (X i) M)
    {N k : ℕ} (n : Fintype.card J ≤ N) (valid : ∀ j, (M j).Valid k) :
    Room.DySum ⟨fun i => (c i).host, fun _ => B⟩
      ⟨fun i => (c i).trunk, fun _ => eave M⟩ (fun i _ => (c i).panel) N k := by
  refine ⟨J,inferInstance,fun j i _ => (c i).leg j, n, ?_,?_⟩
  · intro j
    choose l eq using (fun i => (c i).leg_tap j)
    let t := branch M j
    have v := branch_valid (valid j)
    exact ⟨t.Λ,t.fin,fun x i => l i x,fun _ => t.r,fun x _ => t.e x,
      v.1, fun x _ => v.2.1 x, fun x y _ => v.2.2 x y,fun i _ => eq i⟩
  · funext i j
    rw [Finset.sum_apply,Finset.sum_apply]
    rfl

theorem connect {X : I → D} (P : (i : I) → Sb (bip (X i ⊗ₒ B) (X i ⊗ₒ B)))
    {p ε δ η : ℝ} {N k : ℕ}
    (listen : ∀ i, Sounds M (P i) p ε δ)
    (valid : ∀ j, (M j).Valid k) (bd : ∀ j, len D (M j).D ≤ p)
    (n₁ : Fintype.card J ≤ N) (n₂ : 1 ≤ N)
    (ln : ∀ i, Fintype.card J * p ≤ (N-2 : ℝ) * len D (X i))
    (rn : Fintype.card J * p ≤ N * len D B)
    (cost : ∀ i, Fintype.card J * (δ+ε) + δ ≤ η * len D (X i ⊗ₒ B)) :
    Room.DyTest ⟨X,fun _ => B⟩ (fun i _ => P i) η N k := by
  choose f sc clicks using listen
  choose cpu fit using clicks
  let c i : Console (X i) M := ⟨cpu i⟩
  refine ⟨_,_,_,_,_,⟨?_,?_⟩, ⟨?_, fun _ => (eave_le bd).trans rn⟩,
    panel_dy c n₁ valid, tiny (fun i => (c i).p) n₂, tiny (fun i => (c i).q) n₂,
    fun i _ => ((c i).distance (fit i) (sc i)).trans (cost i)⟩
  · intro i
    refine ((c i).size (fit i)).2.trans ?_
    change _ ≤ N * len D (X i)
    linarith only [ln i]
  · intro i
    exact le_mul_of_one_le_left ((len D).nonneg _) (by exact_mod_cast n₂)
  · intro i
    refine ((c i).size (fit i)).1.trans ?_
    change _ ≤ N * len D (X i)
    linarith only [ln i,(len D).nonneg (X i)]

end Console
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
