module

public import OAI.Probability.Langlands.WeightedSep.Costs
import OAI.Probability.Langlands.WeightedSep.Pad

/-!
# Compression to one test
-/

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Score

variable (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C]
  {I : Type} [Finite I] [Nonempty I]
  {A : Type*}

private theorem block_many (r : A → Test I) (s : Finset A)
    (H : Type) [Finite H] (hs : ∑ i ∈ s, (r i).width ≤ Nat.card H) :
    ∃ g : MatIso (H × I) (H × I),
      ∀ (E : C) (F : Panel I E), 0 < len C E → F.L2 →
        ∑ i ∈ s, (r i).width * (F.replicate (r i).H).moved2 (r i).g ^ 2 ≤
          Nat.card H * (F.replicate H).moved2 g ^ 2 := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty =>
    exact ⟨1, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    let K := Fin (Nat.card H - (r i).width)
    let e : H ≃ (r i).H ⊕ K :=
      bij (by
        rw [Nat.card_sum, Nat.card_fin]
        change _ = (r i).width + _
        omega)
    obtain ⟨g,hg⟩ := ih K (by rw [Nat.card_fin]; omega)
    have : Nonempty H := ⟨e.symm (.inl (Classical.arbitrary _))⟩
    refine ⟨block (cols e I) (r i).g g, ?_⟩
    intro E F he hf
    rw [Finset.sum_insert hi]
    refine (add_le_add le_rfl (hg E F he hf)).trans_eq ?_
    have hp : (Nat.card I : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
    apply mul_left_cancel₀ hp
    conv_rhs =>
      rw [← mul_assoc, mul_comm _ (Nat.card H : ℝ), ← Nat.cast_mul, ← Nat.card_prod,
        rep_beside e F, block_eq _ he (hf.replicate _) (hf.replicate _)]
    rw [Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul]
    simp only [Test.width]
    ring

/-- Fold the nonnegative dual weights across a batch into a single wide
test of given shape. If total requested width is small compared to available
width, rounding costs little, here at most `δ` per price. -/
public theorem compress [Fintype A] (r : A → Test I)
    (H : Type) [Finite H] [Nonempty H] (δ : ℝ)
    (hs : 4 * ∑ i, ((r i).width : ℝ) ≤ Nat.card H * δ)
    (w : A → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ g : MatIso (H × I) (H × I),
      ∀ (E : C) (F : Panel I E) ε, Good ε F → ∀ m p,
        ((view m F).replicate H).moved2 g ^ 2 ≤ p →
        ∑ i, w i * ((r i).cost m F - (p + δ)) ≤ 0 := by
  obtain ⟨n, hn, h⟩ := round_bucket _ Nat.card_pos _ (fun i => (r i).pos) hs w hw
  let B := Σ i, Fin (n i)
  have hs' : ∑ j : B, (r j.1).width ≤ Nat.card H := by
    simpa only [B, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] using hn
  obtain ⟨g,hg⟩ := block_many C (fun j : B => r j.1) _ H hs'
  refine ⟨g, ?_⟩
  intro E F ε hf m p hp
  apply h _ (fun _ => hf.cost_le m _) p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
  have hh : ∑ j : B, (r j.1).width * (r j.1).cost m F ≤
      Nat.card H * ((view m F).replicate H).moved2 g ^ 2 :=
    hg E _ hf.pos (view_l2 m hf.l2)
  simpa only [B, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc] using hh

end OAI.Probability.Langlands.WeightedSep
