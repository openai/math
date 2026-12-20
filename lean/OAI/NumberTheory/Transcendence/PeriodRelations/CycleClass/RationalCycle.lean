module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

/-!
# Rational cycles

`RationalCycle X` is rational cycles (all dimensions) on an object over a field.
`H.qcl c X` sends them to total cohomology. This is just rational linear
extension of `H.prime`, so its image for characteristic-zero coefficients
is precisely the algebraic classes.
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

/-- Rational cycles (all dimensions). -/
abbrev RationalCycle (X : SchFT k) := X.X →₀ ℚ

namespace RationalCycle

def prime (X : SchFT k) (x : X.X) : RationalCycle X := Finsupp.single x 1

@[elab_as_elim] lemma induction {P : RationalCycle X → Prop} (z : RationalCycle X)
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (q : ℚ) a, P a → P (q • a))
    (prime : ∀ x, P (prime X x)) : P z :=
  Finsupp.induction_linear z zero add fun x q => by
    simpa [RationalCycle.prime, Finsupp.smul_single] using smul q _ (prime x)

lemma linearCombination_prime {M : Type v} [AddCommMonoid M] [Module ℚ M]
    (v : X.X → M) (x : X.X) :
    Finsupp.linearCombination ℚ v (prime X x) = v x := by
  rw [prime, Finsupp.linearCombination_single, one_smul]

def ofCycles (X : SchFT k) (r : ℕ) : X.Cycles r →+ RationalCycle X :=
  cycleLift X r fun x _ => prime X x

lemma ofCycles_prime (r : ℕ) (x : X.X) (h : Order.coheight x = r) :
    ofCycles X r (.prime x h) = prime X x :=
  cycleLift_prime ..

end RationalCycle

namespace Coh

variable [CharZero E] (H) (c)

def qcl (X : SchFT k) : RationalCycle X →+ H.Total X :=
  Finsupp.liftAddHom fun x => {
    toFun q := (q : E) • H.prime c X x
    map_zero' := by simp
    map_add' q r := by simp [add_smul] }

lemma qcl_single (x : X.X) (q : ℚ) :
    H.qcl c X (Finsupp.single x q) = (q : E) • H.prime c X x := by
  rw [qcl, Finsupp.liftAddHom_apply_single]; rfl

lemma qcl_prime (X : SchFT k) (x : X.X) :
    H.qcl c X (RationalCycle.prime X x) = H.prime c X x := by
  rw [RationalCycle.prime, qcl_single, Rat.cast_one, one_smul]

lemma qcl_smul (q : ℚ) (z : RationalCycle X) :
    H.qcl c X (q • z) = (q : E) • H.qcl c X z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [smul_add, map_add, h, g, map_add, smul_add]
  | single x a => rw [Finsupp.smul_single, smul_eq_mul, qcl_single, qcl_single,
      Rat.cast_mul, mul_smul]

lemma qcl_ofCycles (r : ℕ) (z : X.Cycles r) :
    H.qcl c X (RationalCycle.ofCycles X r z) = H.totalCycle c X r z := by
  induction z using cycle_induction with
  | prime x hx => rw [RationalCycle.ofCycles_prime, qcl_prime, totalCycle_prime]
  | zero => simp
  | add _ _ h g => rw [map_add, map_add, h, g, map_add]
  | neg _ h => rw [map_neg, map_neg, h, map_neg]

lemma qcl_alg (z : RationalCycle X) : H.qcl c X z ∈ H.alg (H.cycle c) X := by
  induction z using RationalCycle.induction with
  | zero => simp
  | prime x => rw [qcl_prime]; exact H.prime_mem_alg c X x
  | add _ _ h g => rw [map_add]; exact AddSubgroup.add_mem _ h g
  | smul q _ h => rw [qcl_smul]; exact alg_rat _ h

lemma alg_iff_qcl (x : H.Total X) :
    x ∈ H.alg (H.cycle c) X ↔ ∃ z, H.qcl c X z = x := by
  refine ⟨fun h => algInduction x h ?_ ?_, by rintro ⟨_,rfl⟩; exact qcl_alg H c _⟩
  · rintro r y ⟨n,hn,z,hz⟩
    refine ⟨(n : ℚ)⁻¹ • RationalCycle.ofCycles X r z, ?_⟩
    rw [qcl_smul, qcl_ofCycles, ← incl_cycle, hz, map_nsmul,
      ← Nat.cast_smul_eq_nsmul E, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (show (n : E) ≠ 0 by exact_mod_cast hn.ne')]
  · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨_, map_add _ _ _⟩

end Coh

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
