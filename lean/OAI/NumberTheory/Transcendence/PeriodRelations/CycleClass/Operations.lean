module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Numerical
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Multiplicity

/-!
# Coefficients for cycle operations
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace RationalCycle

lemma ofCycles_coeff (r) (z : X.Cycles r) (x : X.X) :
    ofCycles X r z x = z.coeff x := by
  classical
  induction z using cycle_induction with
  | zero => simp
  | prime y _ => simp [ofCycles_prime, prime, Finsupp.single_apply, eq_comm]
  | add _ _ h g => simp [h,g]
  | neg _ h => simp [h]

lemma fundamental_coeff (r) (I : X.X.IdealSheafData) (x : X.X) :
    let p := Order.coheight x = (r : ℕ) ∧ Maximal (· ∈ I.support) x
    (p → ∃ n : ℕ, fundamental X r I x = n ∧
      Module.length (X.X.Os x) (X.X.Os x ⧸ I.stalk x) = n) ∧
    (¬p → fundamental X r I x = 0) := by
  dsimp only
  rw [fundamental, ofCycles_coeff, SFT.fundamental_coeff]
  constructor
  · intro h
    rw [ite_eq_left h, Int.cast_natCast]
    exact ⟨_, rfl, (ENat.natCast_toNat (Scheme.IdealSheafData.colength_lt_top h.2).ne).symm⟩
  · intro h; rw [ite_eq_right h, Int.cast_zero]

lemma push_prime (f : X ⟶ Y) (x : X.X) :
    push f (prime X x) = f.hom.residueDegree x • prime Y (f.hom x) :=
  linearCombination_prime ..

lemma pull_prime (f : X ⟶ Y) (y : Y.X) :
    pull f (prime Y y) = fundamental X (cod Y y) ((pointIdeal y).comap f.hom) :=
  linearCombination_prime ..

open Classical in
lemma degree_prime (X : SchFT k) (x : X.X) :
    degree X (prime X x) = if IsClosed ({x} : Set X.X) then 1 else 0 :=
  linearCombination_prime ..

end RationalCycle

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
