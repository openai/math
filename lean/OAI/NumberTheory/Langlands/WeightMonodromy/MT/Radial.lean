module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI

/-! A smaller subset of the stack laws suffices for constructing chips. -/

@[expose] public noncomputable section


namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square EN

/-! The bank assumptions do not involve shape-specific angular multiplication.
Similarly for the optical assumptions: we only need the stack, not ordinary
windows, and no binary product rule. We state these weaker hypotheses here
to keep the generalization of chip theory local. -/

namespace Bank

class Radial (B : Bank) : Prop where
  control : Control B.geo
  split : Split B.geo
  physicalRad (A : L) : B.geo.rate A = Real.log (Nat.card A)
  shade_const (A : AL) (t : ℝ) :
    B.shade A (fun _ => t) = Em.c B.geo A t

export Radial (physicalRad)

instance radialOfOK (B : Bank) [OK B] : Radial B where
  control := inferInstance
  split := inferInstance
  physicalRad := B.physical
  shade_const := B.shade_const

end Bank

namespace Optic

open ArithmeticGeometry.Langlands

variable {B : Bank} {p : ℕ} [Fact p.Prime] {m : Mode}

structure StackLaws (O : Optic B p m) : Prop where
  glass_stack (A : Sample p 1) (l : ℕ) : Glass B l (WFit m A l) (O.stack A l)

  stack_incl {A C : Sample p 1} (h : A ≤ C) (l : ℕ) {f} :
      WFit m A l f →
      Pulls (O.stack A l f) (O.stack C l f) (Stack.map p l (Sample.incl h))

  stack_trunc (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Sees (O.stack A k f) (O.stack A l f).state (Stack.trunc h)

  stack_shift (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Pulls (O.stack A k (slide (-((l-k : ℕ) * Real.log p)) f)) (O.stack A l f)
        (Stack.shift h)

  stack_thicken (A : Sample p 1) {k l} (h : k ≤ l) {f} :
      WFit m A l f →
      Pulls (O.stack A k f) (O.stack A l f) (Stack.thicken h)

  stack_frob (A : Sample p 1) (l j : ℕ) {f} :
      WFit m A l f →
      Pulls (O.stack A l (slide (j * Real.log p) f)) (O.stack A l f)
        (Stack.map p l (iterateFrobenius A p j))

  stack_stable (A : Sample p 1) (l : ℕ) (c : Stack p l A) {f} :
      WFit m A l f →
      Sees (O.stack A l f) (O.stack A l f).state (fun x : Stack p l A => c * x)

  stack_spend (A : Sample p 1) (l : ℕ) (c : A) (a : Whole p) (d : ℝ)
      (ha : Ball.proj p 1 a = A.embed c) (hd : Depth p a d)
      {f} (hf : WFit m A l f) :
      Pulls (O.stack A l (spend m p d f)) (O.stack A l f)
        (fun x : Stack p l A => Stack.teich p l c * x)

class Radial (O : Optic B p m) : Prop where
  out : O.StackLaws

lemma radial (O : Optic B p m) [Radial O] : O.StackLaws := Radial.out

instance radialOfOK (O : Optic B p m) [OK O] : Radial O where
  out := {
    glass_stack := O.laws.glass_stack
    stack_incl := O.laws.stack_incl
    stack_trunc := O.laws.stack_trunc
    stack_shift := O.laws.stack_shift
    stack_thicken := O.laws.stack_thicken
    stack_frob := O.laws.stack_frob
    stack_stable := O.laws.stack_stable
    stack_spend := O.laws.stack_spend
  }

end Optic
end OAI.NumberTheory.Langlands.WeightMonodromy.MT
