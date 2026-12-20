module

public import OAI.NumberTheory.ShaFiniteness.Flags.Gate
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Basic API for balanced readings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

variable {α : Type*}

/-- Register with alphabet α. -/
structure Reg (α : Type*) where
  bits : Finset ℕ
  code : (bits → Bool) ≃ α

def Reg.apply (r : Reg α) (w : TapeBits) : α := r.code (fun i => w i)

instance : CoeFun (Reg α) (fun _ => TapeBits → α) :=
  ⟨Reg.apply⟩

lemma Reg.dep (r : Reg α) : DependsOn r r.bits :=
  fun _ _ h => congrArg r.code (funext fun i => h i i.prop)

/-- Truncation to specified bits, extended by false. -/
def truncBits {I : Finset ℕ} (x : I → Bool) : TapeBits :=
  fun i => if h : i ∈ I then x ⟨i,h⟩ else false

/-- Fraction satisfying P on a finite type. -/
def frac (P : α → Prop) : ℝ := (Nat.card {a // P a} : ℝ) / Nat.card α

open Filter

/-- Probability on TapeBits. We only care about cylinder events, but it can be convenient
that this extension is finitely additive and invariant under gates without restrictions. -/
def prob (P : TapeBits → Prop) : ℝ :=
  limUnder ((Ultrafilter.of atTop).toFilter) fun I : Finset ℕ =>
    frac (fun x : I → Bool => P (truncBits x))

/-- Depends on finitely many bits. -/
def Local (f : TapeBits → α) : Prop := ∃ I : Finset ℕ, DependsOn f I

/-- Uniform output on the alphabet α. -/
structure Balanced (r : TapeBits → α) : Prop where
  isLocal : Local r
  finite : Finite α
  prob_eq (a : α) : prob (fun w => r w = a) = (Nat.card α : ℝ)⁻¹

end OAI.NumberTheory.ShaFiniteness
