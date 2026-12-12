module

import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import Mathlib.GroupTheory.Congruence.Basic

/-!
# Bundle labels modulo small distance

When working on a limit of classical circuit spaces, one can use this
to label states up to infinitesimal distance, retaining a commutative
monoid in which tensor products go to products.

-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

noncomputable section
open Filter
open scoped Topology
universe u v

namespace BundleLabels

section
variable {X : Type → Type v} [Wires X] {A B C Ω : Type}

theorem label_eq {f : Ω → A} {x : X A} {g : Ω → B} {y : X B} :
    label f x = label g y ↔ ∃ e : A ≃ B, (∀ ω, e (f ω) = g ω) ∧ run e x = y := by
  change Quotient.mk' (Ticket.mk A f x) = Quotient.mk' (Ticket.mk B g y) ↔ _
  constructor
  · intro h; exact Quotient.exact h
  · intro h; apply Quotient.sound; exact h

variable [∀ A, MetricSpace (X A)]

def Gap (a b : Label X Ω) (r : ℝ) : Prop :=
  ∃ (A : Type) (f : Ω → A) (x y : X A), label f x = a ∧ label f y = b ∧ dist x y ≤ r

theorem gap_refl (a : Label X Ω) : Gap a a 0 := by
  refine Quotient.inductionOn a ?_
  rintro ⟨A,f,x⟩
  exact ⟨A,f,x,x,rfl,rfl,(dist_self _).le⟩

namespace Gap
variable {a b c d : Label X Ω} {r s : ℝ}

theorem symm (h : Gap a b r) : Gap b a r := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  exact ⟨A,f,y,x,rfl,rfl,(dist_comm ..).trans_le l⟩

variable [IsometricGates X]

theorem closer {f : Ω → A} {x : X A} (h : Gap (label f x) b r) :
    ∃ y : X A, label f y = b ∧ dist x y ≤ r := by
  obtain ⟨B,g,x',y,hx,rfl,l⟩ := h
  obtain ⟨e,he,rfl⟩ := label_eq.mp hx
  exact ⟨run e y, (label_eq.mpr ⟨e,he,rfl⟩).symm,
    (dist_run ..).trans_le l⟩

theorem id_le {x y : X A} (h : Gap (label id x) (label id y) r) :
    dist x y ≤ r := by
  obtain ⟨y',h',l⟩ := h.closer
  rwa [label_injective h'] at l

theorem trans (h : Gap a b r) (g : Gap b c s) : Gap a c (r+s) := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  obtain ⟨z,rfl,k⟩ := g.closer
  exact ⟨A,f,x,z,rfl,rfl,(dist_triangle ..).trans (add_le_add l k)⟩

theorem mul (h : Gap a b r) (g : Gap c d s) : Gap (a*c) (b*d) (r+s) := by
  obtain ⟨A,f,x,y,rfl,rfl,l⟩ := h
  obtain ⟨B,e,z,w,rfl,rfl,k⟩ := g
  exact ⟨A ◇ B,fun i => (f i,e i),x ⊠ z,y ⊠ w,rfl,rfl,
    (dist_pack_le ..).trans (add_le_add l k)⟩

end Gap
end

section

variable {I : Type u} (l : Filter I)
variable (X : I → Type → Type v) [∀ i, Wires (X i)] [∀ i A, MetricSpace (X i A)]
  [∀ i, IsometricGates (X i)] (Ω : I → Type)

def smallGap : Con (∀ i, Label (X i) (Ω i)) where
  r a b := ∃ r, Tendsto r l (𝓝 0) ∧ ∀ᶠ i in l, Gap (a i) (b i) (r i)
  iseqv := {
    refl _ := ⟨_, tendsto_const_nhds, .of_forall (fun _ => gap_refl _)⟩
    symm := by rintro a b ⟨r,t,h⟩; exact ⟨r,t,h.mono (fun _ g => g.symm)⟩
    trans := by
      rintro a b c ⟨r,t,h⟩ ⟨s,t',h'⟩
      exact ⟨fun i => r i + s i, by simpa using t.add t',
        (h.and h').mono (fun _ g => g.1.trans g.2)⟩
  }
  mul' := by
    rintro a b c d ⟨r,t,h⟩ ⟨s,t',h'⟩
    exact ⟨fun i => r i + s i, by simpa using t.add t',
      (h.and h').mono (fun _ g => g.1.mul g.2)⟩

abbrev LimitLabel := (smallGap l X Ω).Quotient

abbrev cut := (smallGap l X Ω).mk'

variable {Ω} {A B : I → Type}

/-- Labeling a sequence of states, modulo infinitesimal distance -/
def limitLabel (f : ∀ i, Ω i → A i) (x : ∀ i, X i (A i)) :
    LimitLabel l X Ω := cut l X Ω (fun i => label (f i) (x i))

variable {l X} {x y : ∀ i, X i (A i)}

theorem limitLabel_congr (f : ∀ i, Ω i → A i)
    (h : Tendsto (fun i => dist (x i) (y i)) l (𝓝 0)) :
    limitLabel l X f x = limitLabel l X f y :=
  (smallGap l X Ω).eq.mpr
    ⟨_, h, .of_forall (fun i => ⟨_, f i, x i, y i, rfl, rfl, le_rfl⟩)⟩

theorem limitLabel_inj (h : limitLabel l X (fun _ => id) x =
      limitLabel l X (fun _ => id) y) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 0) := by
  obtain ⟨r,t,h⟩ := (smallGap l X A).eq.mp h
  exact squeeze_zero' (.of_forall (fun _ => dist_nonneg))
    (h.mono (fun _ g => g.id_le)) t

end
end BundleLabels
end

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
