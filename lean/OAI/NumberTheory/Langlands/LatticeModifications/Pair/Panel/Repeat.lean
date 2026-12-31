module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel

/-! # The left box is repeated at least once -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel

variable {ι : Type} [Finite ι] {d : ι → ℕ} {p : Panel d} {b : Budget}

open scoped BigOperators

public theorem repeatBox_pos (ok : (p.format b).Ok) : 0 < b.repeatBox := by
  by_contra! h
  let c : p.Label → ℝ := p.cost b (fun _ => (1 : ℝ))
  have zero : ∀ i : (p.format b).Label, Reach (p.format b) i → c i ≤ 0 := by
    intro i hi
    induction hi with
    | box =>
      change (∑ᶠ _ : p.L × Fin b.repeatBox, (1 : ℝ)) ≤ 0
      rw [Nat.le_zero.mp h]
      let := Fintype.ofFinite p.L
      simp [finsum_eq_sum_of_fintype]
    | test t _ ih =>
      specialize ih 0 (Nat.succ_pos _)
      let t' : p.Test := t
      let k := Index b (atTerm t' 0)
      let : Nonempty k := ⟨⟨fun _ => false, by change t'.wt _ = 0; simp [Test.wt]⟩⟩
      let := Fintype.ofFinite k
      change (∑ᶠ _ : k, (1 : ℝ)) ≤ 0 at ih
      simp [finsum_eq_sum_of_fintype] at ih
    | span hyp _ ih =>
      have aux (l : List (p.format b).Label) (w : ∀ j ∈ l, c j ≤ 0) : (l.map c).sum ≤ 0 := by
        induction l with
        | nil => exact le_rfl
        | cons j l ihl =>
          rw [List.map_cons,List.sum_cons]
          exact add_nonpos (w _ (.head _)) (ihl (fun _ h => w _ (.tail _ h)))
      exact (hyp _ (fun _ => zero_le_one)).trans (aux _ ih)
  let x : p.Point := ⟨p.lo, fun i => ⟨le_rfl, by have := p.fits i; omega⟩⟩
  exact (not_le_of_gt one_pos) (by simpa [c] using zero (Label.atom x) (ok.reach _) : (1 : ℝ) ≤ 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel
