module

public import OAI.NumberTheory.Langlands.Tensor.Restricts
public import OAI.NumberTheory.Langlands.Tensor.Semiring
import OAI.NumberTheory.Langlands.Tensor.Contract

/-! # Inclusion and folding for full direct sums -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α ι : Type} [Field K] [Finite X] [Nonempty X] [Finite α]
variable {τ : Tariff K}

namespace Test

theorem Restricts.incl (x y : Test X K) : Restricts τ (x+y) x := by
  induction x using ind with
  | @h α _ A t =>
  induction y using ind with
  | @h β _ B u =>
  rw [mk_add]
  let f : α ↪ α ⊕ β := ⟨Sum.inl, Sum.inl_injective⟩
  have h : (A.coprod B).IsBox (Set.range f) := by
    refine .site (Classical.arbitrary X) ?_
    rintro (a | b) _ h ⟨i,rfl⟩
    · exact ⟨a,rfl⟩
    · exact h.elim
  have e : (A.coprod B).pull f = A := by ext; rfl
  simpa only [e, show Sum.elim t u ∘ f = t from rfl] using Restricts.box_pull (τ := τ) f h (Sum.elim t u)

theorem mk_tag [Fintype ι] (s : Finset X) (hs : s.Nonempty) (hu : ∀ x, x ∈ s)
    (A : Format X α) (t : ι → α → K) :
    Test.mk ((Format.diag s hs).prod A) (fun z => t z.1 z.2) =
      ∑ i, Test.mk A (t i) := by
  classical
  rw [mk_split ((Format.diag s hs).prod A) _ Prod.fst (fun x _ _ h => h.1 (hu x))]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply pad (Prod.mk i)
  exact ⟨by simp, fun _ => ite_eq_left rfl,
    fun z h => ite_eq_right fun e => h ⟨z.2, Prod.ext e.symm rfl⟩⟩

theorem Restricts.fold_sum (hna : τ.side = 0)
    [Fintype ι] (A : Format X α) (t : ι → α → K) :
    Restricts τ (∑ i, Test.mk A (t i)) (Test.mk A (∑ i, t i)) := by
  let := Fintype.ofFinite X
  rw [← mk_tag _ Finset.univ_nonempty (fun _ => Finset.mem_univ _)]
  have e : ∑ i, t i = fun a => ∑ᶠ i, t i a := by ext; simp [finsum_eq_sum_of_fintype]
  rw [e]
  exact Restricts.discard hna _ A _

theorem Restricts.fold_add (hna : τ.side = 0)
    (A : Format X α) (t u : α → K) :
    Restricts τ (Test.mk A t + Test.mk A u) (Test.mk A (t + u)) := by
  simpa using Restricts.fold_sum hna A (fun i : Bool => if i then t else u)

end Test

namespace Price.MatrixLaw

theorem fold_sum {p : Price X K} (hp : p.MatrixLaw τ)
    [Fintype ι] (A : Format X α) (t : ι → α → K) :
    p.eval A (∑ i, t i) ≤ p (∑ i, Test.mk A (t i)) +
      ↑(Nat.card X * τ.side * Real.log (Nat.card ι)) := by
  let := Fintype.ofFinite X
  let s : Finset X := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  have hu : ∀ x, x ∈ s := fun _ => Finset.mem_univ _
  let D := Format.diag (α := ι) s hs
  have eqKey (x) : Nat.card (D.Key x) = Nat.card ι := by
    symm
    exact Nat.card_congr (Equiv.ofBijective (D.key x)
      ⟨fun _ _ h => ((D.key_eq ..).mp h) (hu x), D.surjective_key x⟩)
  have hon : D.On s := fun x hx => (hx (hu x)).elim
  have e : Nat.card X * τ.side * Real.log (Nat.card ι) = τ.side * D.logKey := by
    rw [Format.logKey_on hon]
    simp_rw [eqKey]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := X)]
    ring
  have eq : ∑ i, t i = fun a => ∑ᶠ i, t i a := by ext; simp [finsum_eq_sum_of_fintype]
  rw [e, eq, ← Test.mk_tag s hs hu]
  exact hp.discard D A (fun z => t z.1 z.2)

end Price.MatrixLaw
end OAI.NumberTheory.Langlands.Tensor
