module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Echo
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.PairMobility
public import OAI.NumberTheory.Langlands.Panel.PanelSplit
public import OAI.NumberTheory.Langlands.SparseDefs
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Resonance.Stage.Buzz
import OAI.NumberTheory.Langlands.Panel.PanelLeft

/-!
# Echo theorem from sparse padding and panel laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Registers RankMotion Resonance Real

theorem echoTheorem [Panel.BookAPI] [Panel.SplitAPI]
    (pad : SparsePadding.{0}) (pm : PairMobility) : EchoTheorem := by
  intro n d
  obtain ⟨B,ρ,ε,h⟩ := tune pm n d
  refine ⟨ε, h.eps, ?_⟩
  intro k Y _ _ hk bits
  have : NeZero k := ⟨by omega⟩
  let O := Ω k Y
  have lk : 0 < log k := log_pos (by exact_mod_cast hk)
  have hn : 0 < n := by
    have ho : 1 < Nat.card O := by
      unfold O Ω
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod k), ZMod.card]
      exact hk.trans_le (Nat.le_mul_of_pos_right k Nat.card_pos)
    have pos := (log_pos (by exact_mod_cast ho : (1:ℝ) < Nat.card O)).trans_le bits
    by_contra! hz
    have nz : n = 0 := by omega
    simp [nz] at pos
  refine ⟨{ Ω := O × Book.Pad O
            fin := Fintype.ofFinite _
            rate := (log k)⁻¹
            pos := inv_pos.mpr lk }, ?_⟩
  intro A _ _ obj ok norm V _ c run vert t
  obtain ⟨_,D,d1,d2,d3,P,hr⟩ := ok
  change Panel (O × Book.Pad O) A D at P
  have rate : P.left.rate = (log k)⁻¹ := hr
  suffices H : Stage n d B ρ ε P.left obj from H.clash vert
  refine ⟨h, hn, ?_, ?_, norm, ?_⟩
  · rw [rate, inv_mul_cancel₀ lk.ne']
  · rwa [rate, inv_mul_le_iff₀ lk, mul_comm]
  · intro L r s
    have eqn (z : BookPoint O) : P.left.book L z = (P.book L).left z := by
      ext a : 2
      rw [P.left.ge_book, Book.left_apply, P.ge_book, Panel.slice_left]
    rw [eqn, eqn, P.left.book_rate, Panel.rate_left, ← P.book_rate]
    exact pad (P.book L) r s

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
