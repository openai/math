module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Manufacture
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Single-year budgets
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console.Funds

variable {α β : Type}

theorem cheap (s : Finset α) (f : α → ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r * f a ≤ ε := by
  let c := ∑ a ∈ s, |f a|
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc' := add_pos_of_nonneg_of_pos hc zero_lt_one
  refine ⟨_, div_pos h hc', fun a ha => ?_⟩
  have k : |f a| ≤ c := Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha
  have k' := (le_abs_self _).trans (k.trans (le_add_of_nonneg_right zero_le_one))
  exact (mul_le_mul_of_nonneg_left k' (div_pos h hc').le).trans (div_mul_cancel₀ _ hc'.ne').le

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

theorem eval (S : Screen R e) (h : Live e) (p q : Pkt B.N G) (hq : S.Funded q) :
    len W.C (S.E q (S.j p)) = B.rank ((p.mul q).val R) := by
  apply ((len W.C).iso ((S.read q hq).app p)).trans
  exact (e.len_eval ((p.mul q).val R)).trans (by rw [h.scale, one_mul])

@[expose] noncomputable def due (S : Screen R e) (y : β → Pkt B.N G) (r : β → ℝ)
    (X : S.H.C) (b : β) : ℝ :=
  r b * len W.C (S.E (y b) X)

/-- Buy a finite list of displays. Pay strictly positive rates and
leave arbitrary slack on the finitely many inputs. -/
theorem purchase [GenerationAPI] (R : Graded B.N G) (h : Live e)
    (s : Finset α) (t : Finset β) (x : α → Pkt B.N G) (y : β → Pkt B.N G) (r : β → ℝ)
    (hr : ∀ b, 0 < r b) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Screen R e, (∀ b ∈ t, S.Funded (y b)) ∧
      (∀ X, ∑ b ∈ t, due S y r X b ≤ len S.H.C X) ∧
      ∀ a ∈ s, len S.H.C (S.j (x a)) - ∑ b ∈ t, due S y r (S.j (x a)) b ≤ ε := by
  let I : Type := (b : t) × (y b).idx
  let g (i : I) := Pkt.atom ((y i.1).term i.2).g (tUnit B.N)
  let p : t ⊕ I → Pkt B.N G := Sum.elim (fun b => y b) g
  have cover : ∀ i a, ∃ k, p k = .atom ((p i).term a).g (tUnit B.N) := by
    rintro (b|j) a
    · exact ⟨.inr ⟨b,a⟩, rfl⟩
    · exact ⟨.inr j, rfl⟩
  let f a := ∑ i : I, B.rank (((x a).mul (g i)).val R)
  obtain ⟨δ,hd,hf⟩ := cheap s f he
  obtain ⟨S,funded,hS⟩ := manufacture R h p cover
    (Sum.elim (fun b => r b) (fun _ => δ)) (by rintro (b|i); exact hr b; exact hd)
  have eq X :
      len S.H.C X - ∑ b ∈ t, due S y r X b =
        δ * ∑ i, len W.C (S.E (g i) X) := by
    rw [hS, Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_attach t]
    exact add_sub_cancel_left _ _
  refine ⟨S, fun b hb => funded (.inl ⟨b,hb⟩), fun X => ?_, fun a ha => ?_⟩
  · rw [← sub_nonneg, eq]
    exact mul_nonneg hd.le (Finset.sum_nonneg fun _ _ => (len _).nonneg _)
  · rw [eq]
    simp only [eval S h _ (g _) (funded (.inr _))]
    exact hf a ha

end OAI.NumberTheory.Langlands.LatticeModifications.Console.Funds
