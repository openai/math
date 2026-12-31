module

public import OAI.NumberTheory.Langlands.Tensor.Fold
public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.Tensor.Push

/-! # Ordered semiring properties of restriction -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K α β γ δ : Type} [Field K] {τ : Tariff K}

theorem Price.MatrixLaw.of_rel {p : Price X K} (h0 : p 0 = ⊥)
    (mono : ∀ ⦃x y⦄, Test.Restricts .trivial x y → p y ≤ p x) :
    p.MatrixLaw .trivial := by
  constructor
  intro α β _ _ x M γ _ C t
  by_cases h : M = 0
  · have : act M t = 0 := funext fun _ => by simp [act,h]
    rw [this, Price.eval, Test.mk_zero, h0]
    exact bot_le
  rw [Tariff.op_trivial h, add_zero]
  exact mono (.step x C t M (Tariff.op_trivial_le M))

namespace Test.Restricts

theorem relabel {x y : Test X K} (h : Restricts τ x y) (f : X → Y) :
    Restricts τ (Test.relabel f x) (Test.relabel f y) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ik => exact ih.trans ik
  | step x C t M h =>
    simp only [relabel_mk, Format.map_prod, Format.map_single]
    exact .step (f x) (C.map f) t M h

variable [Nonempty X] [Finite α]

private theorem cheap (a : K) : Tariff.trivial.charge a ≤ 0 := by
  by_cases h : a = 0
  · simp [h]
  exact (Tariff.charge_trivial h).le

theorem to_unit {x : Test X K} (hx : x ≠ 0) : Restricts .trivial x 1 := by
  induction x using ind with | @h α _ A t =>
  obtain ⟨a,ha⟩ : ∃ a, t a ≠ 0 :=
    not_forall.mp fun h => hx (mk_eq_zero.mpr (funext h))
  let f : Unit ↪ α := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hf : A.IsBox (Set.range f) := by
    rw [show Set.range f = {a} from Set.range_const]
    exact .singleton _
  refine (box_pull f hf t).trans ?_
  rw [Subsingleton.elim (A.pull f) Format.triv]
  rw [show t ∘ f = fun _ => t a from rfl]
  simpa only [inv_mul_cancel₀ ha, one_def] using
    weight Format.triv (Classical.arbitrary X) (fun _ => (t a)⁻¹)
      (fun _ _ _ => rfl) (fun _ : Unit => t a) (fun _ => cheap _)

variable [Finite X]

theorem of_card (A : Format X α) (t : α → K) :
    Restricts .trivial (Nat.card α) (Test.mk A t) := by
  let := Fintype.ofFinite X
  let D : Format X α := .diag _ Finset.univ_nonempty
  have h : D.Reads A id := by
    intro x a b h
    rw [h (Finset.mem_univ x)]
  apply trans (y := Test.mk D t)
  · rw [← mk_diag _ Finset.univ_nonempty (fun _ => Finset.mem_univ _)]
    simpa only [mul_one] using weight D (Classical.arbitrary X) t
      (fun _ _ h => congrArg t (h (Finset.mem_univ _))) (fun _ => 1) (fun _ => cheap _)
  · simpa only [pushArray_id] using pushArray (τ := .trivial) rfl h t

theorem cast_of_le {m n : ℕ} (h : m ≤ n) : Restricts τ (n : Test X K) (m : Test X K) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact incl ..

private def stack (t : α × γ → K) (u : δ → K) :
    (α ⊕ Unit) × (γ ⊕ δ) → K
  | (.inl a, .inl c) => t (a,c)
  | (.inr _, .inr d) => u d
  | _ => 0

private theorem stack_mk [Finite γ] [Finite δ] (x : X) (C : Format X γ) (D : Format X δ)
    (t : α × γ → K) (u : δ → K) :
    Test.mk ((Format.single x).prod C) t + Test.mk D u =
      Test.mk ((Format.single x).prod (C.coprod D)) (stack t u) := by
  rw [mk_add]
  refine Test.pad (Sum.elim (fun a => (.inl a.1,.inl a.2)) (fun d => (.inr (),.inr d))) ⟨?_,?_,?_⟩
  · rintro _ (_ | _) (_ | _) <;> simp
  · rintro (_ | _) <;> rfl
  · rintro ⟨a | _, c | d⟩ h
    · exact (h ⟨.inl (a,c),rfl⟩).elim
    · rfl
    · rfl
    · exact (h ⟨.inr d,rfl⟩).elim

variable {x y z w : Test X K}

-- Lift the elementary operation by an identity block.
theorem add_right (h : Restricts τ x y) (hna : τ.side = 0) (z : Test X K) :
    Restricts τ (x+z) (y+z) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih ik => exact ih.trans ik
  | @step α β γ _ _ _ x C t M h =>
    induction z using ind with | @h δ _ D u =>
    let N : Matrix (β ⊕ Unit) (α ⊕ Unit) K :=
      Matrix.of <| Sum.elim (fun b => Sum.elim (M b) (fun _ => 0))
        (fun _ => Sum.elim (fun _ => 0) (fun _ => 1))
    have e : act N (stack t u) = stack (act M t) u := by
      let := Fintype.ofFinite α
      funext ⟨b,c⟩
      cases b <;> cases c <;>
        simp [act, N, stack, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    rw [stack_mk, stack_mk, ← e]
    apply step
    rw [τ.op_nonarch_le hna] at h ⊢
    rintro (_ | _) (_ | _)
    · exact h _ _
    all_goals simp [N]

theorem add_left (h : Restricts τ x y) (hna : τ.side = 0) (z : Test X K) :
    Restricts τ (z+x) (z+y) := by
  rw [add_comm, add_comm z]
  exact h.add_right hna z

theorem add (h : Restricts τ x y) (hna : τ.side = 0) (k : Restricts τ z w) :
    Restricts τ (x+z) (y+w) :=
  (h.add_right hna z).trans (k.add_left hna y)

end Test.Restricts

theorem Test.exists_cast_restricts [Finite X] [Nonempty X] (x : Test X K) :
    ∃ m : ℕ, Restricts .trivial m x := by
  induction x using ind
  exact ⟨_,.of_card ..⟩

end OAI.NumberTheory.Langlands.Tensor
