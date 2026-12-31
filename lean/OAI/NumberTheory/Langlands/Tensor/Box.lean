module

public import OAI.NumberTheory.Langlands.Tensor.Simulates
public import OAI.NumberTheory.Langlands.Tensor.Format.IsBox.Box

/-!
# Sitewise weights and cuts
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α : Type} [Field K]


variable [Finite α]
variable {τ : Tariff K} {p : Price X K}

section

variable (A : Format X α) (x : X)
variable (w : α → K) (hw : ∀ a b, A.eqAt x a b → w a = w b)
variable (t : α → K)

include hw

private theorem diagonal {c} (h : ∀ a, τ.charge (w a) ≤ c) :
    ∃ (u : A.Key x × α → K) (M : Matrix (A.Key x) (A.Key x) K), τ.op M ≤ c ∧
    Test.mk A t = Test.mk ((Format.single x).prod A) u ∧
    Test.mk A (fun a => w a * t a) = Test.mk ((Format.single x).prod A) (act M u) := by
  classical
  let M := Matrix.diagonal (A.byKey x w hw)
  let f : α → A.Key x × α := fun a => (A.key x a,a)
  have hf : A.Encodes ((Format.single x).prod A) f := by
    intro y a b
    simp only [Format.prod_eqAt, Format.single_eqAt, f, Format.key_eq]
    exact ⟨And.right, fun h => ⟨fun e => e ▸ h, h⟩⟩
  have eq {i j} (hne : M i j ≠ 0) : i = j := by
    by_contra ne
    exact hne (Matrix.diagonal_apply_ne _ ne)
  have coeff (i : A.Key x × α) :
      act M (pad f t) i = A.byKey x w hw i.1 * pad f t i := by
    rw [act, finsum_eq_single _ i.1]
    · simp [M]
    · intro j hj
      unfold M
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_mul]
  refine ⟨_,M,?_,hf.mk t,?_⟩
  · apply τ.op_monomial
    · exact fun _ _ _ e d => (eq e).trans (eq d).symm
    · exact fun _ _ _ e d => (eq e).symm.trans (eq d)
    · intro i j
      rcases eq_or_ne i j with rfl | ne
      · obtain ⟨a,rfl⟩ := A.surjective_key x i
        simpa [M] using h a
      unfold M
      rw [Matrix.diagonal_apply_ne _ ne, Tariff.charge_zero]
      exact bot_le
  · refine Test.pad f ⟨hf, fun a => ?_, fun i hi => ?_⟩
    · rw [coeff, pad_apply hf.injective]
      rfl
    · rw [coeff, pad_zero _ hi, mul_zero]

theorem Test.Restricts.weight (h : ∀ a, τ.charge (w a) ≤ 0) :
    Test.Restricts τ (Test.mk A t) (Test.mk A (fun a => w a * t a)) := by
  obtain ⟨u,M,hM,e,d⟩ := diagonal A x w hw t h
  rw [e,d]
  exact .step x A u M hM

end

theorem Price.MatrixLaw.weight (hp : p.MatrixLaw τ)
    (A : Format X α) (x : X)
    (w : α → K) (hw : ∀ a b, A.eqAt x a b → w a = w b)
    (t : α → K) {c} (h : ∀ a, τ.charge (w a) ≤ c) :
    p.eval A (fun a => w a * t a) ≤ p.eval A t + c := by
  obtain ⟨u,M,hM,e,d⟩ := diagonal A x w hw t h
  rw [Price.eval, Price.eval, e,d]
  exact (hp.matrix x M).mono hM A u

variable {A : Format X α} {P : Set α}

namespace Test.Restricts

theorem box [DecidablePred (· ∈ P)] (h : A.IsBox P) (t : α → K) :
    Test.Restricts τ (Test.mk A t) (Test.mk A (fun a => if a ∈ P then t a else 0)) := by
  classical
  let R x a := ∃ b, b ∈ P ∧ A.eqAt x a b
  have key (s : Finset α) : ∃ u, Test.Restricts τ (Test.mk A t) (Test.mk A u) ∧
      (∀ a, a ∈ P → u a = t a) ∧ ∀ a ∈ s, ¬a ∈ P → u a = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨t,.refl _,fun _ _ => rfl,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨u,r,good,bad⟩ := ih
      by_cases ha : a ∈ P
      · exact ⟨u,r,good,fun b hb hn => bad b ((Finset.mem_insert.mp hb).resolve_left
          (fun e => hn (e ▸ ha))) hn⟩
      obtain ⟨x,hx⟩ := not_forall.mp (show ¬∀ x, R x a from fun e => ha (h a e))
      let w : α → K := fun b => if R x b then 1 else 0
      have hw (b c) (e : A.eqAt x b c) : w b = w c := by
        have f : R x b ↔ R x c :=
          ⟨fun ⟨i,hi,k⟩ => ⟨i,hi,Format.eqAt_trans (Format.eqAt_symm e) k⟩,
            fun ⟨i,hi,k⟩ => ⟨i,hi,Format.eqAt_trans e k⟩⟩
        simp [w,f]
      have hc (b) : τ.charge (w b) ≤ 0 := by unfold w; split <;> simp
      refine ⟨_,r.trans (.weight A x w hw u hc), fun b hb => ?_, fun b hbs hn => ?_⟩
      · have : R x b := ⟨b,hb,A.eqAt_refl ..⟩
        rw [good b hb, show w b = 1 from ite_eq_left this, one_mul]
      · rcases Finset.mem_insert.mp hbs with rfl | hb
        · simp [w,hx]
        · rw [bad b hb hn, mul_zero]
  let := Fintype.ofFinite α
  obtain ⟨u,r,g,b⟩ := key Finset.univ
  have e : u = fun a => if a ∈ P then t a else 0 := by
    funext a
    split
    · exact g a ‹_›
    · exact b a (Finset.mem_univ _) ‹_›
  exact e ▸ r

theorem box_pull {β : Type} [Finite β] (f : β ↪ α)
    (h : A.IsBox (Set.range f)) (t : α → K) :
    Test.Restricts τ (Test.mk A t) (Test.mk (A.pull f) (t ∘ f)) := by
  classical
  convert box (τ := τ) h t using 1
  refine Test.pad f ⟨fun _ _ _ => Iff.rfl, ?_, fun _ hn => ite_eq_right hn⟩
  exact fun b => ite_eq_left (Set.mem_range_self b)

end Test.Restricts

namespace Price.MatrixLaw

theorem box (hp : p.MatrixLaw τ) [DecidablePred (· ∈ P)] (h : A.IsBox P) (t : α → K) :
    p.eval A (fun a => if a ∈ P then t a else 0) ≤ p.eval A t :=
  hp.of_restricts (.box h t)

theorem box_pull (hp : p.MatrixLaw τ) {β : Type} [Finite β] (f : β ↪ α)
    (h : A.IsBox (Set.range f)) (t : α → K) :
    p.eval (A.pull f) (t ∘ f) ≤ p.eval A t :=
  hp.of_restricts (.box_pull f h t)

end Price.MatrixLaw
end OAI.NumberTheory.Langlands.Tensor
