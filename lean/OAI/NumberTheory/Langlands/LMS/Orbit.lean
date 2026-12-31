module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Row orbits

Tensor monoid of states up to row isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] (S : LMS C) {A B : Row C}

def orbitSetoid : Setoid (Σ A, S A) where
  r x y := ∃ e : x.1.Iso y.1, S.act e x.2 = y.2
  iseqv := {
    refl x := ⟨.refl _, S.act_refl _⟩
    symm := by
      rintro x y ⟨e, h⟩
      exact ⟨e.symm, by rw [← h, ← S.act_trans, e.self_trans_symm, S.act_refl]⟩
    trans := by
      rintro x y z ⟨e, h⟩ ⟨f, h'⟩
      exact ⟨e.trans f, by rw [S.act_trans, h, h']⟩
  }

def Orbit := Quotient S.orbitSetoid

def orbit (x : S A) : S.Orbit := Quotient.mk _ ⟨A, x⟩

theorem orbit_eq_iff {x : S A} {y : S B} :
    S.orbit x = S.orbit y ↔ ∃ e : A.Iso B, S.act e x = y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem orbit_act (e : A.Iso B) (x : S A) :
    S.orbit (S.act e x) = S.orbit x := (S.orbit_eq_iff.mpr ⟨e, rfl⟩).symm

@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem Orbit.induction {S : LMS C} {motive : S.Orbit → Prop} (x : S.Orbit)
    (mk : ∀ {D} (y : S D), motive (S.orbit y)) : motive x :=
  Quotient.inductionOn x fun _ => mk _

instance : One S.Orbit := ⟨S.orbit (0 : S 1)⟩

instance : Mul S.Orbit where
  mul := Quotient.lift₂ (fun x y => S.orbit (S.mul x.2 y.2)) (by
    rintro x y x' y' ⟨e, h⟩ ⟨f, h'⟩
    exact S.orbit_eq_iff.mpr ⟨e.mul f, by rw [S.act_mul, h, h']⟩)

theorem orbit_mul (x : S A) (y : S B) :
    S.orbit (S.mul x y) = S.orbit x * S.orbit y := rfl

instance : CommMonoid S.Orbit where
  one_mul x := by
    cases x
    exact S.orbit_eq_iff.mpr ⟨_, S.act_oneMul _⟩
  mul_one x := by
    cases x
    exact S.orbit_eq_iff.mpr ⟨_, S.act_mulOne _⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    exact S.orbit_eq_iff.mpr ⟨_, S.act_mulAssoc ..⟩
  mul_comm x y := by
    cases x; cases y
    exact S.orbit_eq_iff.mpr ⟨_, S.act_mulComm ..⟩

end OAI.NumberTheory.Langlands.LMS
