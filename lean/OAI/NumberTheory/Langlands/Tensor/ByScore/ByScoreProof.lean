module

public import OAI.NumberTheory.Langlands.Tensor.ByScore
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Sector

/-!
# Sector characterization with local score totals
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor.ByScore

open Analysis.Langlands

variable {X K α L : Type} [Field K] [Finite α] [Fintype L]
  (p : Price X K) (A : Format X α) (v : α → K) (f : L → α → ℝ)

private theorem avg_le (x y : WithBot ℝ) {n : ℕ} (hn : 0 < n) :
    WithBot.map (fun z : ℝ => z / n) x ≤ y ↔ x ≤ n • y := by
  cases x with
  | bot => simp
  | coe x =>
    cases y with
    | bot =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [succ_nsmul]
    | coe y =>
      rw [← WithBot.coe_nsmul, WithBot.map_coe, WithBot.coe_le_coe,
        WithBot.coe_le_coe, nsmul_eq_mul]
      exact div_le_iff₀' (by positivity)

private theorem price_le (c : WithBot ℝ) :
    price p A v f ≤ wExtend c ↔
      ∀ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) s,
        amount p A v f ι s ≤ Fintype.card ι • c := by
  simp only [price, iSup_le_iff, wExtend_le]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => avg_le _ _ Fintype.card_pos

open Price.ScoreProof

public theorem formula {τ} (hp : p.Law τ)
    (hf : ∀ l, ∃ x, ∀ u w, A.eqAt x u w → f l u = f l w) :
    price p A v f = wExtend (p.score A v (fun w => ∑ l, f l w)) := by
  apply le_antisymm
  · rw [price_le]
    intro ι _ _ s
    refine lower hp v (ι := ι) ⟨sector f ι s, ∑ l, s l, ?_, ?_⟩
    · intro w hw l
      obtain ⟨x,hx⟩ := hf l
      obtain ⟨u,hu,e⟩ := hw x
      rw [← hu l]
      exact Finset.sum_congr rfl fun i _ => hx _ _ (e i)
    · intro w hw
      rw [sp, Finset.sum_comm]
      exact (Finset.sum_congr rfl (fun l _ => hw l)).ge
  · rcases eq_or_ne (price p A v f) ⊤ with e|e
    · rw [e]; exact le_top
    obtain ⟨c, hc⟩ := exists_wExtend e
    rw [← hc, wExtend_le]
    refine upper_split hp A ?_
    intro ι _ _ w _
    let s l := ∑ i, f l (w i)
    refine le_trans ?_ ((price_le ..).mp hc.ge ι inferInstance inferInstance s)
    have sub : A.sector w ⊆ sector f ι s := by
      intro u hu l
      obtain ⟨x,hx⟩ := hf l
      obtain ⟨π,h⟩ := hu x
      exact Fintype.sum_equiv π _ _ fun i => hx _ _ (h i)
    have mask := hp.mask (A.sector_isBox w)
      ((sector f ι s).indicator (tp v))
    rw [Set.indicator_indicator, Set.inter_eq_left.mpr sub] at mask
    rw [sp, Finset.sum_comm]
    exact add_le_add mask le_rfl

end OAI.NumberTheory.Langlands.Tensor.ByScore
