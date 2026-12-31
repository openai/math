module

public import OAI.NumberTheory.Langlands.Law.Branch.Conclude
import OAI.NumberTheory.Langlands.Law.Branch.Program
import OAI.NumberTheory.Langlands.Law.Branch.Fit

/-! # Selector applied to square-zero tuples -/

namespace OAI.NumberTheory.Langlands.Law.Branch

public theorem selector : Selector := by
  classical
  intro B ι _
  -- Alphabet with unit and at least one letter per operator.
  let α := Fin (2 ^ Fintype.card ι)
  have ca : Fintype.card α = 2 ^ Fintype.card ι := Fintype.card_fin _
  obtain ⟨e⟩ : Nonempty (Option ι ↪ α) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [ca, Fintype.card_option]
    exact Nat.lt_two_pow_self
  let f := Function.invFun e
  have fe : Function.LeftInverse f e := Function.leftInverse_invFun e.injective
  let μ (a b : α) := if f a = none then some b else if f b = none then some a else none
  obtain ⟨D,C,cp,k₀,h⟩ := programs B (e none) μ ca
  refine ⟨D, 18 * D, C, cp, k₀, ?_⟩
  intro k hk A _ _ _ _ _ seed x nil
  obtain ⟨i,r,P,pos,m,F,-,prog⟩ := h k hk seed.marked
  let z (y) : Chip A (e none) :=
    ⟨(x y).obj, fun a => (f a).elim (aid _) (x y).arr, by rw [fe]; rfl⟩
  have mul (y) : (z y).HasTable μ := by
    intro a b
    dsimp [z,μ]
    cases ha : f a <;> cases hb : f b <;> simp [ha,hb,nil y _ _]
  have zp (y) : 0 < len A (z y).obj := (x y).pos
  obtain ⟨X,xp,⟨L⟩⟩ := layout_exists (I := Lane k) z P zp pos
  obtain ⟨loss,bal,gap⟩ := prog z zp mul L xp
  refine ⟨_, ?_, fun y => L.leafSlots _ y i, m, L.out F, ?_, bal, gap⟩
  · rw [NFlag.len_copies, card_back]
    positivity
  · intro j
    have eq (y) : (x y).arr j = (z y).op (e (some j)) := by dsimp [z]; rw [fe]; rfl
    simp_rw [eq]
    exact loss _

end OAI.NumberTheory.Langlands.Law.Branch
