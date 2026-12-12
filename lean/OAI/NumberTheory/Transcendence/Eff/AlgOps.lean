module

public import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.Eff.ModuleDefs
public import OAI.NumberTheory.Transcendence.Eff.RingHom
public import Mathlib.Algebra.Algebra.Pi

/-!
# Basic effective algebraic operations

Subtraction, powers, numerals, list sums/products; operations in Pi and Prod.
For integer and rational arithmetic (including casting and integer powers
etc.) see the later arithmetic file.

Automation conventions:
* Use standard notation `x + y`, `x • y`, etc.
* Bundles like `fieldOps` are convenient. We tend to state rules with small
  prerequisites (e.g., Pi multiplication just needs component multiplication).
* For relating algebra operations, the basic operation for automation is
  the **bundled** `algebraMap`; from that and multiplication, we can also
  handle scalar multiplication. (Not going in both directions.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## Derived operations -/

@[effect] theorem can_sub :
    Can (ALL (R : Type u) [ERep R] [SubNegMonoid R],
      getE (fun x y : R => x + y) ⟶ₑ getE (fun x : R => -x) ⟶ₑ
      getE (fun x y : R => x - y)) := by
  eff_intro R _ _ _ _ x y
  rw [sub_eq_add_neg]
  eff

@[effect] theorem can_div :
    Can (ALL (R : Type u) [ERep R] [DivInvMonoid R],
      getE (fun x y : R => x * y) ⟶ₑ getE (fun x : R => x⁻¹) ⟶ₑ
      getE (fun x y : R => x / y)) := by
  eff_intro R _ _ _ _ x y
  rw [div_eq_mul_inv]
  eff

@[effect] theorem can_pow :
    Can (ALL (R : Type u) [ERep R] [Monoid R],
      mulOps R ⟶ₑ getE (fun (x : R) (n : ℕ) => x ^ n)) := by
  eff_intro R _ _ _ x
  eff_apply can_nat_induction (fun n => getE (x ^ n))
  · rw [pow_zero]
    eff
  · eff_intro n _
    rw [pow_succ]
    eff

@[effect] theorem can_nsmul :
    Can (ALL (R : Type u) [ERep R] [AddMonoid R],
      addOps R ⟶ₑ smulOps ℕ R) := by
  eff_intro R _ _ _
  eff_apply can_nat_induction (fun n => getE (fun x : R => n • x))
  · simp only [zero_nsmul]
    eff
  · eff_intro n _ x
    rw [succ_nsmul]
    eff

@[effect] theorem can_natCast :
    Can (ALL (R : Type u) [ERep R] [AddMonoidWithOne R],
      addOps R ⟶ₑ getE (1 : R) ⟶ₑ
      getE (Nat.cast (R := R))) := by
  eff_intro R _ _ _ _
  eff_apply can_nat_induction (fun n => getE (n : R))
  · rw [Nat.cast_zero]
    eff
  · eff_intro n _
    rw [Nat.cast_succ]
    eff

@[effect low] theorem can_ofNat :
    Can (ALL (R : Type u) [ERep R] [NatCast R],
      getE (Nat.cast (R := R)) ⟶ₑ
      INPUT n, ALL [Nat.AtLeastTwo n], getE (OfNat.ofNat n : R)) := by
  eff_intro R _ _ _ n _
  eff_change getE (n : R)
  eff

@[effect] theorem can_list_sum :
    Can (ALL (R : Type u) [ERep R] [Add R] [Zero R],
      addOps R ⟶ₑ getE (@List.sum R _ _)) := by
  unfold List.sum
  eff

@[effect] theorem can_list_prod :
    Can (ALL (R : Type u) [ERep R] [Mul R] [One R],
      mulOps R ⟶ₑ getE (@List.prod R _ _)) := by
  unfold List.prod
  eff

@[effect] theorem can_natCastRingHom :
    Can (ALL (R : Type u) [ERep R] [NonAssocSemiring R],
      getE (Nat.cast (R := R)) ⟶ₑ getE (Nat.castRingHom R)) := by
  eff_intro R _ _ h
  eff_apply h

@[effect] theorem can_natCastAddHom :
    Can (ALL (R : Type u) [ERep R] [AddMonoidWithOne R],
      getE (Nat.cast (R := R)) ⟶ₑ getE (Nat.castAddMonoidHom R)) := by
  eff_intro R _ _ h
  eff_apply h

/-! ## Scalar multiplication -/

@[effect] theorem can_algebraMap_nat :
    Can (ALL (R : Type u) [ERep R] [Semiring R] [Algebra ℕ R],
      getE (Nat.cast (R := R)) ⟶ₑ getE (algebraMap ℕ R)) := by
  eff_intro R _ _ _ _
  rw [Subsingleton.elim (algebraMap ℕ R) (Nat.castRingHom R)]
  eff

@[effect] theorem can_algebraMap_self :
    Can (ALL (R : Type u) [ERep R] [CommSemiring R], getE (algebraMap R R)) := by
  eff_intro R _ _
  rw [Algebra.algebraMap_self]
  eff

@[effect] theorem can_smul_self :
    Can (ALL (R : Type u) [ERep R] [Mul R],
      getE (fun x y : R => x * y) ⟶ₑ smulOps R R) := by
  eff_intro R _ _ h
  eff_apply h

@[effect low] theorem can_smul_algebra :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S]
      [CommSemiring R] [Semiring S] [Algebra R S],
      getE (algebraMap R S) ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ smulOps R S) := by
  eff_intro R S _ _ _ _ _ _ _ r x
  rw [Algebra.smul_def]
  eff

theorem can_algebraMap_of_smul :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S]
      [CommSemiring R] [Semiring S] [Algebra R S],
      smulOps R S ⟶ₑ getE (1 : S) ⟶ₑ getE (algebraMap R S)) := by
  eff_intro R S _ _ _ _ _ _ _ r
  rw [Algebra.algebraMap_eq_smul_one]
  eff

/-! ## Products -/

@[effect] theorem can_prod_zero :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Zero R] [Zero S],
      getE (0 : R) ⟶ₑ getE (0 : S) ⟶ₑ
      getE (0 : R × S)) := by
  eff_intro R S _ _ _ _ _ _
  eff_change getE ((0 : R), (0 : S))
  eff

@[effect] theorem can_prod_one :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [One R] [One S],
      getE (1 : R) ⟶ₑ getE (1 : S) ⟶ₑ
      getE (1 : R × S)) := by
  eff_intro R S _ _ _ _ _ _
  eff_change getE ((1 : R), (1 : S))
  eff

@[effect] theorem can_prod_add :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Add R] [Add S],
      getE (fun x y : R => x + y) ⟶ₑ getE (fun x y : S => x + y) ⟶ₑ
      getE (fun x y : R × S => x + y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 + y.1, x.2 + y.2)
  eff

@[effect] theorem can_prod_mul :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Mul R] [Mul S],
      getE (fun x y : R => x * y) ⟶ₑ getE (fun x y : S => x * y) ⟶ₑ
      getE (fun x y : R × S => x * y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 * y.1, x.2 * y.2)
  eff

@[effect] theorem can_prod_sub :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Sub R] [Sub S],
      getE (fun x y : R => x - y) ⟶ₑ getE (fun x y : S => x - y) ⟶ₑ
      getE (fun x y : R × S => x - y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 - y.1, x.2 - y.2)
  eff

@[effect] theorem can_prod_div :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Div R] [Div S],
      getE (fun x y : R => x / y) ⟶ₑ getE (fun x y : S => x / y) ⟶ₑ
      getE (fun x y : R × S => x / y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 / y.1, x.2 / y.2)
  eff

@[effect] theorem can_prod_neg :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Neg R] [Neg S],
      getE (fun x : R => -x) ⟶ₑ getE (fun x : S => -x) ⟶ₑ
      getE (fun x : R × S => -x)) := by
  eff_intro R S _ _ _ _ _ _ x
  eff_change getE (-x.1, -x.2)
  eff

@[effect] theorem can_prod_inv :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Inv R] [Inv S],
      getE (fun x : R => x⁻¹) ⟶ₑ getE (fun x : S => x⁻¹) ⟶ₑ
      getE (fun x : R × S => x⁻¹)) := by
  eff_intro R S _ _ _ _ _ _ x
  eff_change getE (x.1⁻¹, x.2⁻¹)
  eff

@[effect] theorem can_prod_smul :
    Can (ALL (R : Type u) (M : Type v) (N : Type w) [ERep R] [ERep M] [ERep N]
      [SMul R M] [SMul R N],
      smulOps R M ⟶ₑ smulOps R N ⟶ₑ smulOps R (M × N)) := by
  eff_intro R M N _ _ _ _ _ _ _ r x
  eff_change getE (r • x.1, r • x.2)
  eff

@[effect] theorem can_prod_algebraMap :
    Can (ALL (R : Type u) (A : Type v) (B : Type w) [ERep R] [ERep A] [ERep B]
      [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B],
      getE (algebraMap R A) ⟶ₑ getE (algebraMap R B) ⟶ₑ
      getE (algebraMap R (A × B))) := by
  eff_intro R A B _ _ _ _ _ _ _ _ _ _ x
  rw [Prod.algebraMap_apply]
  eff

/-! ## Function spaces -/

@[effect] theorem can_pi_zero :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Zero (R i)],
      (INPUT i, getE (0 : R i)) ⟶ₑ
      getE (0 : ∀ i, R i)) := by
  eff_intro ι R _ _ _ _ i
  eff_change getE (0 : R i)
  eff

@[effect] theorem can_pi_one :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, One (R i)],
      (INPUT i, getE (1 : R i)) ⟶ₑ
      getE (1 : ∀ i, R i)) := by
  eff_intro ι R _ _ _ _ i
  eff_change getE (1 : R i)
  eff

@[effect] theorem can_pi_add :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Add (R i)],
      (INPUT i, getE (fun x y : R i => x + y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x + y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) + (y i))
  eff

@[effect] theorem can_pi_mul :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Mul (R i)],
      (INPUT i, getE (fun x y : R i => x * y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x * y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) * (y i))
  eff

@[effect] theorem can_pi_sub :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Sub (R i)],
      (INPUT i, getE (fun x y : R i => x - y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x - y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) - (y i))
  eff

@[effect] theorem can_pi_div :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Div (R i)],
      (INPUT i, getE (fun x y : R i => x / y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x / y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) / (y i))
  eff

@[effect] theorem can_pi_neg :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Neg (R i)],
      (INPUT i, getE (fun x : R i => -x)) ⟶ₑ
      getE (fun x : ∀ i, R i => -x)) := by
  eff_intro ι R _ _ _ _ x i
  eff_change getE (-(x i))
  eff

@[effect] theorem can_pi_inv :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Inv (R i)],
      (INPUT i, getE (fun x : R i => x⁻¹)) ⟶ₑ
      getE (fun x : ∀ i, R i => x⁻¹)) := by
  eff_intro ι R _ _ _ _ x i
  eff_change getE ((x i)⁻¹)
  eff

@[effect] theorem can_pi_smul :
    Can (ALL (ι : Type u) (R : Type v) (M : ι → Type w)
      [ERep ι] [ERep R] [∀ i, ERep (M i)] [∀ i, SMul R (M i)],
      (INPUT i, smulOps R (M i)) ⟶ₑ smulOps R (∀ i, M i)) := by
  eff_intro ι R M _ _ _ _ _ r x i
  eff_change getE (r • x i)
  eff

@[effect] theorem can_pi_smul' :
    Can (ALL (ι : Type u) (R : ι → Type v) (M : ι → Type w)
      [ERep ι] [∀ i, ERep (R i)] [∀ i, ERep (M i)] [∀ i, SMul (R i) (M i)],
      (INPUT i, smulOps (R i) (M i)) ⟶ₑ smulOps (∀ i, R i) (∀ i, M i)) := by
  eff_intro ι R M _ _ _ _ _ r x i
  eff_change getE (r i • x i)
  eff

@[effect] theorem can_pi_algebraMap :
    Can (ALL (ι : Type u) (R : Type v) (A : ι → Type w)
      [ERep ι] [ERep R] [∀ i, ERep (A i)]
      [CommSemiring R] [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)],
      (INPUT i, getE (algebraMap R (A i))) ⟶ₑ getE (algebraMap R (∀ i, A i))) := by
  eff_intro ι R A _ _ _ _ _ _ _ x i
  eff_change getE (algebraMap R (A i) x)
  eff

@[effect] theorem can_pi_algebraMap' :
    Can (ALL (ι : Type u) (R : ι → Type v) (A : ι → Type w)
      [ERep ι] [∀ i, ERep (R i)] [∀ i, ERep (A i)]
      [∀ i, CommSemiring (R i)] [∀ i, Semiring (A i)] [∀ i, Algebra (R i) (A i)],
      (INPUT i, getE (algebraMap (R i) (A i))) ⟶ₑ getE (algebraMap (∀ i, R i) (∀ i, A i))) := by
  eff_intro ι R A _ _ _ _ _ _ _ x i
  eff_change getE (algebraMap (R i) (A i) (x i))
  eff

@[effect] theorem can_pi_single :
    Can (ALL (ι : Type u) (M : ι → Type v) [ERep ι] [∀ i, ERep (M i)]
      [DecidableEq ι] [∀ i, Zero (M i)],
      decEqE ι ⟶ₑ (INPUT i, getE (0 : M i)) ⟶ₑ
      getE (Pi.single (M := M))) := by
  unfold Pi.single
  eff

@[effect] theorem can_pi_mulSingle :
    Can (ALL (ι : Type u) (M : ι → Type v) [ERep ι] [∀ i, ERep (M i)]
      [DecidableEq ι] [∀ i, One (M i)],
      decEqE ι ⟶ₑ (INPUT i, getE (1 : M i)) ⟶ₑ
      getE (Pi.mulSingle (M := M))) := by
  unfold Pi.mulSingle
  eff

/-! ## Inherited operations on subtypes

Automatic when the instances and definitional compatibilities synthesize.
If that fails, try manually with `eff_apply`, proving compatibility.
-/

/-- Synthesis side condition: an equality eligible when the sides are
definitionally equal to the instance synthesizer. -/
class EffSame {α : Sort u} (x y : α) : Prop where eq : x = y

instance effSameRefl {α : Sort u} (x : α) : EffSame x x := ⟨rfl⟩

@[effect low] theorem can_subtype_zero :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Zero R] [Zero (Subtype p)]
      [EffSame (0 : Subtype p).val (0 : R)],
      getE (0 : R) ⟶ₑ getE (0 : Subtype p)) := by
  eff_intro R _ p _ _ h _
  eff_rep
  rw [h.eq]
  eff

@[effect low] theorem can_subtype_one :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [One R] [One (Subtype p)]
      [EffSame (1 : Subtype p).val (1 : R)],
      getE (1 : R) ⟶ₑ getE (1 : Subtype p)) := by
  eff_intro R _ p _ _ h _
  eff_rep
  rw [h.eq]
  eff

@[effect low] theorem can_subtype_add :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Add R] [Add (Subtype p)]
      [EffSame (fun x y : Subtype p => (x + y).val) (fun x y => x.val + y.val)],
      getE (fun x y : R => x + y) ⟶ₑ getE (fun x y : Subtype p => x + y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

@[effect low] theorem can_subtype_mul :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Mul R] [Mul (Subtype p)]
      [EffSame (fun x y : Subtype p => (x * y).val) (fun x y => x.val * y.val)],
      getE (fun x y : R => x * y) ⟶ₑ getE (fun x y : Subtype p => x * y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

@[effect low] theorem can_subtype_sub :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Sub R] [Sub (Subtype p)]
      [EffSame (fun x y : Subtype p => (x - y).val) (fun x y => x.val - y.val)],
      getE (fun x y : R => x - y) ⟶ₑ getE (fun x y : Subtype p => x - y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

@[effect low] theorem can_subtype_div :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Div R] [Div (Subtype p)]
      [EffSame (fun x y : Subtype p => (x / y).val) (fun x y => x.val / y.val)],
      getE (fun x y : R => x / y) ⟶ₑ getE (fun x y : Subtype p => x / y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

@[effect low] theorem can_subtype_neg :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Neg R] [Neg (Subtype p)]
      [EffSame (fun x : Subtype p => (-x).val) (fun x => -x.val)],
      getE (fun x : R => -x) ⟶ₑ getE (fun x : Subtype p => -x)) := by
  eff_intro R _ p _ _ h _ x
  eff_rep
  rw [congrFun h.eq x]
  eff

@[effect low] theorem can_subtype_inv :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Inv R] [Inv (Subtype p)]
      [EffSame (fun x : Subtype p => (x⁻¹).val) (fun x => x.val⁻¹)],
      getE (fun x : R => x⁻¹) ⟶ₑ getE (fun x : Subtype p => x⁻¹)) := by
  eff_intro R _ p _ _ h _ x
  eff_rep
  rw [congrFun h.eq x]
  eff

@[effect low] theorem can_subtype_smul :
    Can (ALL (R : Type u) (M : Type v) [ERep R] [ERep M] (p : M → Prop)
      [SMul R M] [SMul R (Subtype p)]
      [EffSame (fun (r : R) (x : Subtype p) => (r • x).val) (fun r x => r • x.val)],
      smulOps R M ⟶ₑ smulOps R (Subtype p)) := by
  eff_intro R M _ _ p _ _ h _ r x
  eff_rep
  rw [congrFun (congrFun h.eq r) x]
  eff

@[effect low] theorem can_subtype_smul_source :
    Can (ALL (R : Type u) (M : Type v) [ERep R] [ERep M] (p : R → Prop)
      [SMul R M] [SMul (Subtype p) M]
      [EffSame (fun (r : Subtype p) (x : M) => r • x) (fun r x => r.val • x)],
      smulOps R M ⟶ₑ smulOps (Subtype p) M) := by
  eff_intro R M _ _ p _ _ h _ r x
  rw [congrFun (congrFun h.eq r) x]
  eff

-- For compatibility of algebra maps we test the scalar action on 1.
-- This way we don't need unfolding through compositions or other
-- constructions on bundled ring homomorphisms during instance synthesis.
@[effect low] theorem can_subtype_algebraMap :
    Can (ALL (R : Type u) (A : Type v) [ERep R] [ERep A] (p : A → Prop)
      [CommSemiring R] [Semiring A] [Semiring (Subtype p)] [Algebra R A]
      [Algebra R (Subtype p)]
      [EffSame (fun r : R => (r • (1 : Subtype p)).val) (fun r => r • (1 : A))],
      getE (algebraMap R A) ⟶ₑ getE (algebraMap R (Subtype p))) := by
  eff_intro R A _ _ p _ _ _ _ _ h _ r
  eff_rep
  rw [Algebra.algebraMap_eq_smul_one, congrFun h.eq r, ← Algebra.algebraMap_eq_smul_one]
  eff

@[effect low] theorem can_subtype_algebraMap_source :
    Can (ALL (R : Type u) (A : Type v) [ERep R] [ERep A] (p : R → Prop)
      [CommSemiring R] [Semiring A] [CommSemiring (Subtype p)] [Algebra R A]
      [Algebra (Subtype p) A]
      [EffSame (fun r : Subtype p => r • (1 : A)) (fun r => r.val • (1 : A))],
      getE (algebraMap R A) ⟶ₑ getE (algebraMap (Subtype p) A)) := by
  eff_intro R A _ _ p _ _ _ _ _ h _ r
  rw [Algebra.algebraMap_eq_smul_one, congrFun h.eq r, ← Algebra.algebraMap_eq_smul_one]
  eff

@[effect low] theorem can_subtype_algebraMap_inclusion :
    Can (ALL (A : Type u) [ERep A] (p : A → Prop)
      [Semiring A] [CommSemiring (Subtype p)] [Algebra (Subtype p) A]
      [EffSame (fun r : Subtype p => r • (1 : A)) (fun r => r.val * (1 : A))],
      getE (algebraMap (Subtype p) A)) := by
  eff_intro A _ p _ _ _ h r
  rw [Algebra.algebraMap_eq_smul_one, congrFun h.eq r, mul_one]
  eff

/-! ## Order operations

`≤` preferred as the basic comparison for automation.
-/

def decLeE (α : Type u) [ERep α] [LE α] : ETask := getE (@LE.le α _)

theorem can_eq_of_le :
    Can (ALL (α : Type u) [ERep α] [PartialOrder α],
      decLeE α ⟶ₑ decEqE α) := by
  eff_intro α _ _ _ x y
  rw [le_antisymm_iff]
  eff

@[effect] theorem can_lt :
    Can (ALL (α : Type u) [ERep α] [Preorder α],
      decLeE α ⟶ₑ getE (fun x y : α => x < y)) := by
  eff_intro α _ _ _ x y
  rw [lt_iff_le_not_ge]
  eff

@[effect] theorem can_min :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      decLeE α ⟶ₑ getE (fun x y : α => min x y)) := by
  eff_intro α _ _ _ x y
  rw [min_def]
  eff

@[effect] theorem can_max :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      decLeE α ⟶ₑ getE (fun x y : α => max x y)) := by
  eff_intro α _ _ _ x y
  rw [max_def]
  eff

@[effect] theorem can_abs :
    Can (ALL (α : Type u) [ERep α] [Lattice α] [AddGroup α],
      getE (fun x : α => -x) ⟶ₑ getE (fun x y : α => x ⊔ y) ⟶ₑ
      getE (@abs α _ _)) := by
  unfold abs
  eff

@[effect] theorem can_subtype_le :
    Can (ALL (α : Type u) [ERep α] [LE α] (p : α → Prop),
      decLeE α ⟶ₑ decLeE (Subtype p)) := by
  eff_intro α _ _ p _ x y
  eff_change getE (x.val ≤ y.val)
  eff

@[effect] theorem can_prod_le :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [LE α] [LE β],
      decLeE α ⟶ₑ decLeE β ⟶ₑ decLeE (α × β)) := by
  eff_intro α β _ _ _ _ _ _ x y
  eff_change getE (x.1 ≤ y.1 ∧ x.2 ≤ y.2)
  eff

@[effect] theorem can_pi_le :
    Can (ALL (ι : Type u) (α : ι → Type v) [ERep ι] [∀ i, ERep (α i)] [∀ i, LE (α i)],
      listAll ι ⟶ₑ (INPUT i, decLeE (α i)) ⟶ₑ decLeE (∀ i, α i)) := by
  eff_intro ι α _ _ _ _ _ x y
  eff_change getE (∀ i, x i ≤ y i)
  eff

@[effect] theorem can_prod_min :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Min R] [Min S],
      getE (fun x y : R => x ⊓ y) ⟶ₑ getE (fun x y : S => x ⊓ y) ⟶ₑ
      getE (fun x y : R × S => x ⊓ y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 ⊓ y.1, x.2 ⊓ y.2)
  eff

@[effect] theorem can_pi_min :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Min (R i)],
      (INPUT i, getE (fun x y : R i => x ⊓ y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x ⊓ y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) ⊓ (y i))
  eff

@[effect low] theorem can_subtype_min :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Min R] [Min (Subtype p)]
      [EffSame (fun x y : Subtype p => (x ⊓ y).val) (fun x y => x.val ⊓ y.val)],
      getE (fun x y : R => x ⊓ y) ⟶ₑ getE (fun x y : Subtype p => x ⊓ y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

@[effect] theorem can_prod_max :
    Can (ALL (R : Type u) (S : Type v) [ERep R] [ERep S] [Max R] [Max S],
      getE (fun x y : R => x ⊔ y) ⟶ₑ getE (fun x y : S => x ⊔ y) ⟶ₑ
      getE (fun x y : R × S => x ⊔ y)) := by
  eff_intro R S _ _ _ _ _ _ x y
  eff_change getE (x.1 ⊔ y.1, x.2 ⊔ y.2)
  eff

@[effect] theorem can_pi_max :
    Can (ALL (ι : Type u) (R : ι → Type v) [ERep ι] [∀ i, ERep (R i)] [∀ i, Max (R i)],
      (INPUT i, getE (fun x y : R i => x ⊔ y)) ⟶ₑ
      getE (fun x y : ∀ i, R i => x ⊔ y)) := by
  eff_intro ι R _ _ _ _ x y i
  eff_change getE ((x i) ⊔ (y i))
  eff

@[effect low] theorem can_subtype_max :
    Can (ALL (R : Type u) [ERep R] (p : R → Prop) [Max R] [Max (Subtype p)]
      [EffSame (fun x y : Subtype p => (x ⊔ y).val) (fun x y => x.val ⊔ y.val)],
      getE (fun x y : R => x ⊔ y) ⟶ₑ getE (fun x y : Subtype p => x ⊔ y)) := by
  eff_intro R _ p _ _ h _ x y
  eff_rep
  rw [congrFun (congrFun h.eq x) y]
  eff

/-! ## Tests -/

example :
    Can (ALL (ι : Type) (R : Type) [ERep ι] [ERep R] [CommRing R],
      enumRing R ⟶ₑ ringOps (ι → R) ∧ₑ getE (42 : ι → R) ∧ₑ
      getE (algebraMap R (ι → R)) ∧ₑ smulOps (ι → R) (ι → R)) := by
  eff

example :
    Can (ALL (ι : Type) (R : ι → Type) [ERep ι] [∀ i, ERep (R i)] [∀ i, Field (R i)],
      (INPUT i, enumField (R i)) ⟶ₑ fieldOps (∀ i, R i) ∧ₑ
      getE (fun x l => 27 / ((l : List (∀ i, R i)).sum + 1) - x)) := by
  eff

example : Eff (fun x y : ℕ → ℕ → ℕ => 4 + x * y) := by eff

example :
    Can (ALL (R : Type u) (M : Type v) [ERep R] [ERep M] [Ring R] [AddCommGroup M]
      [Module R M] (p : Submodule R M),
      moduleOps R M ⟶ₑ moduleOps R p) := by
  eff

example :
    Can (ALL (R : Type u) (A : Type v) [ERep R] [ERep A] [CommRing R] [CommRing A]
      [Algebra R A] (B : Subalgebra R A),
      ringOps A ⟶ₑ getE (algebraMap R A) ⟶ₑ ringOps B ∧ₑ getE (algebraMap R B)
        ∧ₑ getE (algebraMap B A)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
