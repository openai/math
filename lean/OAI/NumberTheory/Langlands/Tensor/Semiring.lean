module

public import OAI.NumberTheory.Langlands.Tensor.Test.Product
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Semiring of tests

On a nonempty finite set of sites, use full direct sum as addition.
Thus a natural number cast to `Test` denotes a shared index.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X α β γ δ K : Type} [Finite X] [Nonempty X]

namespace Format

/-- Binary direct sum with tag readable everywhere. -/
def coprod (A : Format X α) (B : Format X β) : Format X (α ⊕ β) where
  eqAt x := Sum.elim (fun a => Sum.elim (A.eqAt x a) (fun _ => False))
    (fun b => Sum.elim (fun _ => False) (B.eqAt x b))
  equiv x := by
    constructor
    · exact Sum.rec (fun _ => A.eqAt_refl _ _) (fun _ => B.eqAt_refl _ _)
    · rintro (_ | _) (_ | _) h <;> first | exact eqAt_symm h | exact h.elim
    · rintro (_ | _) (_ | _) (_ | _) h k <;>
        first | exact eqAt_trans h k | exact h.elim | exact k.elim
  sep := by
    rintro (_ | _) (_ | _) h
    · exact congrArg _ (A.sep h)
    · exact (h (Classical.arbitrary X)).elim
    · exact (h (Classical.arbitrary X)).elim
    · exact congrArg _ (B.sep h)
  finite := Set.toFinite _

variable (A : Format X α) (B : Format X β) (x : X)

@[simp] theorem coprod_inl (a a' : α) :
    (A.coprod B).eqAt x (.inl a) (.inl a') ↔ A.eqAt x a a' := Iff.rfl

@[simp] theorem coprod_inr (b b' : β) :
    (A.coprod B).eqAt x (.inr b) (.inr b') ↔ B.eqAt x b b' := Iff.rfl

@[simp] theorem coprod_inl_inr (a b) :
    ¬ (A.coprod B).eqAt x (.inl a) (.inr b) := id

@[simp] theorem coprod_inr_inl (a b) :
    ¬ (A.coprod B).eqAt x (.inr b) (.inl a) := id

end Format

namespace Test

section
variable [Zero K]

private theorem add_pad [Finite α] [Finite β] [Finite γ] [Finite δ]
    {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
    {t : α → K} {u : β → K} {v w f g}
    (h : Pads A t C v f) (k : Pads B u D w g) :
    Test.mk (A.coprod B) (Sum.elim t u) = Test.mk (C.coprod D) (Sum.elim v w) := by
  apply pad (Sum.map f g)
  constructor
  · rintro x (_ | _) (_ | _)
    · exact h.fmt ..
    · rfl
    · rfl
    · exact k.fmt ..
  · exact Sum.rec h.coeff k.coeff
  · rintro (c | d) hn
    · exact h.zero c fun ⟨a,e⟩ => hn ⟨.inl a, congrArg _ e⟩
    · exact k.zero d fun ⟨b,e⟩ => hn ⟨.inr b, congrArg _ e⟩

omit [Finite X] [Nonempty X] in
private theorem pad_self (A : Format X α) (t : α → K) : Pads A t A t id :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ h => (h ⟨_, rfl⟩).elim⟩

instance : Add (Test X K) where
  add := lift (fun A t =>
    lift (fun B u => Test.mk (A.coprod B) (Sum.elim t u))
      (by intros; apply add_pad (pad_self A t) ‹_›)) <| by
        intro _ _ _ _ _ _ _ _ _ h
        funext z
        induction z using ind
        simp only [lift_mk]
        exact add_pad h (pad_self ..)

theorem mk_add [Finite α] [Finite β] (A : Format X α) (B : Format X β)
    (t : α → K) (u : β → K) :
    Test.mk A t + Test.mk B u = Test.mk (A.coprod B) (Sum.elim t u) := by
  simp only [HAdd.hAdd, Add.add, lift_mk]

private theorem addC (x y : Test X K) : x + y = y + x := by
  induction x using ind
  induction y using ind
  rw [mk_add, mk_add]
  apply mk_equiv (Equiv.sumComm ..)
  · rintro _ (_ | _) (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl

private theorem addZ (x : Test X K) : x + 0 = x := by
  induction x using ind
  rw [show (0 : Test X K) = Test.mk (α := Empty) .triv 0 from rfl, mk_add]
  symm
  apply mk_equiv (Equiv.sumEmpty _ _).symm <;> intros <;> rfl

instance : AddCommMonoid (Test X K) where
  add_assoc x y z := by
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_add]
    apply mk_equiv (Equiv.sumAssoc ..)
    · rintro _ ((_ | _) | _) ((_ | _) | _) <;> rfl
    · rintro ((_ | _) | _) <;> rfl
  add_zero := by exact addZ
  zero_add x := by exact (addC 0 x).trans (addZ x)
  add_comm := by exact addC
  nsmul := nsmulRec

end


section
variable [CommMonoidWithZero K]

private theorem distribR (x y z : Test X K) : (x + y) * z = x*z + y*z := by
  induction x using ind
  induction y using ind
  induction z using ind
  simp only [mk_add, mk_mul]
  apply mk_equiv (Equiv.sumProdDistrib ..)
  · rintro _ ⟨_ | _, _⟩ ⟨_ | _, _⟩
    · rfl
    · exact (false_and ..).to_iff.symm
    · exact (false_and ..).to_iff.symm
    · rfl
  · rintro ⟨_ | _, _⟩ <;> rfl

instance : CommSemiring (Test X K) where
  right_distrib := by exact distribR
  left_distrib x y z := by rw [mul_comm, distribR, mul_comm y, mul_comm z]

end

section
variable [Zero K]

/-- Split along tags readable everywhere, here expressed using masks. -/
theorem mk_split [Finite α] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Format X α) (t : α → K) (tag : α → ι)
    (read : ∀ x a b, A.eqAt x a b → tag a = tag b) :
    Test.mk A t = ∑ i : ι, Test.mk A fun a => if tag a = i then t a else 0 := by
  suffices ∀ s : Finset ι, Test.mk A (fun a => if tag a ∈ s then t a else 0) =
      ∑ i ∈ s, Test.mk A fun a => if tag a = i then t a else 0 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    exact mk_zero A
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih, mk_add]
    apply pad (fun a => if tag a = i then .inl a else .inr a)
    constructor
    · intro x a b
      split_ifs with ha hb hb
      · rfl
      · exact ⟨False.elim, fun h => hb ((read x b a (Format.eqAt_symm h)).trans ha)⟩
      · exact ⟨False.elim, fun h => ha ((read x a b h).trans hb)⟩
      · rfl
    · intro a
      by_cases ha : tag a = i <;> simp [ha]
    · rintro (a | a) h
      · exact ite_eq_right fun ha => h ⟨a, ite_eq_left ha⟩
      · exact ite_eq_right fun has => h ⟨a, ite_eq_right fun (ha : tag a = i) => hi (ha ▸ has)⟩

theorem mk_direct {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (s : Finset X) (hs : s.Nonempty) (hall : ∀ x, x ∈ s)
    (A : ∀ i, Format X (α i)) (hA : ∀ i, (A i).On s) (t : ∀ i, α i → K) :
    Test.mk (Format.direct s hs A hA) (fun z => t z.1 z.2) =
      ∑ i, Test.mk (A i) (t i) := by
  classical
  rw [mk_split _ _ Sigma.fst (fun x _ _ => Format.direct_eqAt_tag _ _ _ _ _ _ _ (hall x))]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply pad (Sigma.mk i)
  constructor
  · intros; exact Format.direct_eqAt_same ..
  · exact fun _ => ite_eq_left rfl
  · rintro ⟨j,b⟩ h
    apply ite_eq_right
    change j ≠ i
    rintro rfl
    exact h ⟨b,rfl⟩

end

variable [CommMonoidWithZero K]

theorem mk_diag [Finite α]
    (s : Finset X) (hs : s.Nonempty) (hall : ∀ x, x ∈ s) :
    Test.mk (Format.diag s hs) (fun _ : α => (1 : K)) = Nat.card α := by
  classical
  let := Fintype.ofFinite α
  rw [mk_split (Format.diag s hs) _ id (fun x _ _ h => h (hall x))]
  suffices ∀ i : α, Test.mk (Format.diag s hs)
      (fun a => if id a = i then (1 : K) else 0) = 1 by
    simp only [this, Nat.card_eq_fintype_card]
    simp
  intro i
  rw [one_def]
  symm
  apply pad (fun _ => i)
  exact ⟨fun _ _ _ => by simp, fun _ => ite_eq_left rfl, fun _ h => ite_eq_right fun e => h ⟨(), e.symm⟩⟩

theorem cast_def (s : Finset X) (hs : s.Nonempty) (hall : ∀ x, x ∈ s) (n : ℕ) :
    (n : Test X K) = Test.mk (Format.diag s hs) (fun _ : Fin n => (1 : K)) := by
  rw [mk_diag _ _ hall, Nat.card_fin]

end Test
end OAI.NumberTheory.Langlands.Tensor
