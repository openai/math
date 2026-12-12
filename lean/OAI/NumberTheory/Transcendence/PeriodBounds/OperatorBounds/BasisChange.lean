module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
# Changes of basis

All (`Twist`), bounded (`Mov`), and gates (`AdmissibleGate`).
Adapted from AdmissibleGate above and Schanuel.Presentation.CellAction;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology

variable {ι : Type}

open Matrix
open scoped Kronecker
variable {m : ValuedScale ι}

namespace ValuationType.On

variable {f : ValuationType} {a b : ℝ}
  {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {M : Matrix X Y ℂ}

lemma mul {N : Matrix Y Z ℂ} (h : f.On M a) (g : f.On N b) :
    f.On (M * N) (a * b) := by
  cases f
  · exact Op.mul h g
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.mul h g

lemma kronecker {N : Matrix Z W ℂ} (h : f.On M a) (g : f.On N b) :
    f.On (M ⊗ₖ N) (a * b) := by
  cases f
  · exact Op.kronecker h g
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.kronecker h g

end ValuationType.On

namespace AdmissibleGate

variable {X Y Z W : Frame ι} {M : Mats X Y}

/-- Charged log of operator norm is bounded above in the ultralimit. -/
def Limited (m : ValuedScale ι) (M : Mats X Y) : Prop :=
  ∃ L : ℝ, ∀ᶠ i in m.U, m.fire.On (M i) (Real.exp (L / m.t i))

lemma Tight.limited (h : Tight m M) : Limited m M := ⟨_, h 1 one_pos⟩

lemma Limited.one : Limited m (X := X) (Y := X) 1 :=
  Tight.limited (.of_on (.of_forall fun _ => .one))

lemma Limited.perm (e : ∀ i, X i ≃ Y i) :
    Limited m (X := Y) (Y := X) (fun i => (e i).pmat ℂ) :=
  Tight.limited (.of_on (.of_forall fun _ => .perm _))

lemma Limited.mul {N : Mats Y Z} (h : Limited m M) (g : Limited m N) :
    Limited m (X := X) (Y := Z) (fun i => M i * N i) := by
  obtain ⟨L,h⟩ := h
  obtain ⟨K,g⟩ := g
  refine ⟨L+K, ?_⟩
  filter_upwards [h,g] with i hi gi
  rw [add_div, Real.exp_add]; exact hi.mul gi

lemma Limited.kronecker {N : Mats Z W} (h : Limited m M) (g : Limited m N) :
    Limited m (X := X.prod Z) (Y := Y.prod W) (fun i => M i ⊗ₖ N i) := by
  obtain ⟨L,h⟩ := h
  obtain ⟨K,g⟩ := g
  refine ⟨L+K, ?_⟩
  filter_upwards [h,g] with i hi gi
  rw [add_div, Real.exp_add]; exact hi.kronecker gi

end AdmissibleGate

structure Twist (X Y : Safe m) where
  mat : Mats Y.toFrame X
  back : Mats X.toFrame Y
  forward (i) : mat i * back i = 1
  backward (i) : back i * mat i = 1
  field : InMats m.K mat
  field' : InMats m.K back

attribute [simp] Twist.forward Twist.backward

variable {X Y Z V : Safe m}

abbrev AdmissibleGate.twist (d : AdmissibleGate X Y) : Twist X Y :=
  ⟨_, _, d.forward, d.backward, d.field, d.field'⟩

namespace Twist

@[ext] lemma ext {d e : Twist X Y} (h : d.mat = e.mat) : d = e := by
  have k : d.back = e.back := by
    funext i
    rw [← Matrix.mul_one (d.back i), ← e.forward i, ← Matrix.mul_assoc,
      ← h, backward, Matrix.one_mul]
  cases d; cases e; congr

abbrev ident (X : Safe m) : Twist X X := (AdmissibleGate.ident X).twist

abbrev perm (e : ∀ i, X i ≃ Y i) : Twist X Y := (AdmissibleGate.perm e).twist

abbrev inv (d : Twist X Y) : Twist Y X :=
  ⟨d.back, d.mat, d.backward, d.forward, d.field', d.field⟩

abbrev seq (d : Twist X Y) (e : Twist Y Z) : Twist X Z :=
  ⟨fun i => e.mat i * d.mat i, fun i => d.back i * e.back i,
    fun i => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (d.mat i), forward, Matrix.one_mul, forward],
    fun i => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.back i), backward, Matrix.one_mul, backward],
    e.field.mul d.field, d.field'.mul e.field'⟩

abbrev par (d : Twist X Y) (e : Twist Z V) : Twist (X.prod Z) (Y.prod V) :=
  ⟨fun i => d.mat i ⊗ₖ e.mat i, fun i => d.back i ⊗ₖ e.back i,
    fun _ => by rw [← mul_kronecker_mul, forward, forward, one_kronecker_one],
    fun _ => by rw [← mul_kronecker_mul, backward, backward, one_kronecker_one],
    d.field.kron e.field, d.field'.kron e.field'⟩

lemma surj (d : Twist X Y) (i) : Surj (d.mat i) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, d.forward _⟩

lemma card_eq (d : Twist X Y) (i) : Fintype.card (X i) = Fintype.card (Y i) :=
  le_antisymm (d.inv.surj i).card_le (d.surj i).card_le

lemma bulk_eq (d : Twist X Y) : X.bulk = Y.bulk := by
  ext i
  exact congrArg (fun n : ℕ => (n:ℝ)) (d.card_eq i)

end Twist

structure Mov (X Y : Safe m) extends Twist X Y where
  bounded : AdmissibleGate.Limited m mat
  bounded' : AdmissibleGate.Limited m back

namespace Mov

@[ext] lemma ext {d e : Mov X Y} (h : d.mat = e.mat) : d = e := by
  cases d; cases e; congr; exact Twist.ext h

abbrev ident (X : Safe m) : Mov X X :=
  ⟨.ident _, .one, .one⟩

abbrev perm (e : ∀ i, X i ≃ Y i) : Mov X Y :=
  ⟨.perm e, .perm _, .perm _⟩

abbrev inv (d : Mov X Y) : Mov Y X :=
  ⟨d.toTwist.inv, d.bounded', d.bounded⟩

abbrev seq (d : Mov X Y) (e : Mov Y Z) : Mov X Z :=
  ⟨d.toTwist.seq e.toTwist, e.bounded.mul d.bounded, d.bounded'.mul e.bounded'⟩

abbrev par (d : Mov X Y) (e : Mov Z V) : Mov (X.prod Z) (Y.prod V) :=
  ⟨d.toTwist.par e.toTwist, d.bounded.kronecker e.bounded, d.bounded'.kronecker e.bounded'⟩

end Mov
end OAI.NumberTheory.Transcendence.PeriodBounds
