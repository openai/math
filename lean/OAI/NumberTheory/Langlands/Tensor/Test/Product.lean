module

public import OAI.NumberTheory.Langlands.Tensor.TestBasic
public import OAI.NumberTheory.Langlands.Tensor.Power
import Mathlib.Data.Fintype.BigOperators

/-! # Multiplicative structure on tests -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Test

variable {X K α β γ δ : Type} [CommMonoidWithZero K]

private theorem outer_pad [Finite α] [Finite β] [Finite γ] [Finite δ]
    {A : Format X α} {B : Format X β} {C : Format X γ} {D : Format X δ}
    {t : α → K} {u : β → K} {v w f g}
    (h : Pads A t C v f) (k : Pads B u D w g) :
    Test.mk (A.prod B) (outer t u) = Test.mk (C.prod D) (outer v w) := by
  apply pad (fun i => (f i.1, g i.2))
  constructor
  · exact fun _ _ _ => and_congr (h.fmt ..) (k.fmt ..)
  · exact fun _ => congrArg₂ (· * ·) (h.coeff _) (k.coeff _)
  · rintro ⟨c,d⟩ hn
    by_cases hc : c ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hc
      have hd : d ∉ Set.range g := by
        rintro ⟨b,rfl⟩
        exact hn ⟨(a,b),rfl⟩
      exact mul_eq_zero_of_right _ (k.zero _ hd)
    · exact mul_eq_zero_of_left (h.zero _ hc) _

private theorem refl_pad (A : Format X α) (t : α → K) : Pads A t A t id :=
  ⟨fun _ _ _ => Iff.rfl, fun _ => rfl, fun _ h => (h ⟨_, rfl⟩).elim⟩

instance : Mul (Test X K) where
  mul := lift (fun A t =>
    lift (fun B u => Test.mk (A.prod B) (outer t u))
      (by intros; apply outer_pad (refl_pad A t) ‹_›)) <| by
    intro _ _ _ _ _ _ _ _ _ h
    funext T
    induction T using ind with
    | _ B u =>
      simp only [lift_mk]
      exact outer_pad h (refl_pad B u)

theorem mk_mul [Finite α] [Finite β] (A : Format X α) (B : Format X β)
    (t : α → K) (u : β → K) :
    Test.mk A t * Test.mk B u = Test.mk (A.prod B) (outer t u) := by
  simp only [HMul.hMul, Mul.mul, lift_mk]

instance : One (Test X K) := ⟨Test.mk .triv (fun _ : Unit => (1 : K))⟩

theorem one_def : (1 : Test X K) = Test.mk .triv (fun _ : Unit => (1 : K)) := rfl

private theorem comm (t u : Test X K) : t * u = u * t := by
  induction t using ind
  induction u using ind
  rw [mk_mul, mk_mul]
  exact mk_equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => mul_comm ..)

private theorem right_one (t : Test X K) : t * 1 = t := by
  induction t using ind
  rw [one_def, mk_mul]
  exact mk_equiv (Equiv.prodPUnit _)
    (fun _ _ _ => (and_iff_left trivial).symm) (fun _ => (mul_one _).symm)

private theorem right_zero (t : Test X K) : t * 0 = 0 := by
  induction t using ind
  change _ * Test.mk (α := Empty) .triv 0 = 0
  rw [mk_mul, mk_eq_zero]
  exact Subsingleton.elim _ _

instance : CommMonoidWithZero (Test X K) where
  mul_assoc x y z := by
    induction x using ind
    induction y using ind
    induction z using ind
    simp only [mk_mul]
    exact mk_equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc.symm)
      (fun _ => (mul_assoc ..).symm)
  mul_comm := by exact comm
  mul_one := by exact right_one
  one_mul t := by exact (comm ..).trans (right_one t)
  mul_zero := by exact right_zero
  zero_mul t := by exact (comm ..).trans (right_zero t)

instance [NoZeroDivisors K] : NoZeroDivisors (Test X K) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y
    induction x using ind
    induction y using ind
    rw [mk_mul, mk_eq_zero, mk_eq_zero, mk_eq_zero]
    rename_i A t _ _ B u
    intro e
    contrapose! e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e.1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp e.2
    exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

instance [Nontrivial K] : Nontrivial (Test X K) :=
  ⟨1, 0, by rw [one_def, Ne, mk_eq_zero]; exact Function.ne_iff.mpr ⟨(),one_ne_zero⟩⟩

theorem mk_pi {ι : Type} [hι : Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (A : ∀ i, Format X (α i)) (t : ∀ i, α i → K) :
    Test.mk (Format.pi A) (tpi t) = ∏ i, Test.mk (A i) (t i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro I J _ e ih α _ A t
    let := Fintype.ofEquiv J e.symm
    rw [← e.prod_comp (fun i => Test.mk (A i) (t i)), ← ih]
    apply mk_equiv (Equiv.piCongrLeft' α e.symm)
    · intro x a b
      simp only [Format.pi_eqAt]
      symm
      exact e.surjective.forall
    · intro a
      simp only [tpi, finprod_eq_prod_of_fintype]
      exact e.prod_comp (fun i => t i (a i))
  · intro α _ A t
    rw [Fintype.prod_empty, one_def]
    apply mk_equiv (Equiv.ofUnique ..)
    · intro x a b
      cases Subsingleton.elim a b
      simp
    · simp [tpi, finprod_eq_prod_of_fintype]
  · intro I _ ih α _ A t
    rw [Fintype.prod_option, ← ih, mk_mul]
    apply mk_equiv Equiv.piOptionEquivProd
    · intro x a b
      simp only [Format.pi_eqAt, Format.prod_eqAt]
      symm
      exact Option.forall
    · intro a
      simp only [outer, tpi, finprod_eq_prod_of_fintype]
      exact (Fintype.prod_option (fun i => t i (a i))).symm

theorem mk_pow [Finite α] (A : Format X α) (t : α → K) (n : ℕ) :
    Test.mk (A.pow n) (tpow t n) = Test.mk A t ^ n := by
  simp [Format.pow, tpow, mk_pi]

end OAI.NumberTheory.Langlands.Tensor.Test
