module
public import OAI.Yamabe.Monopole.Configurations
public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies

namespace OAI

/-! # Families of configurations -/

@[expose] public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D : Type} [TopologicalSpace D] [Space D]

/-- A smooth family of configurations, within a fixed spatial set. -/
def ConfigFamilyWithin (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : D → Configuration X)
    (s : Set X) (p : D) (x : X) : Prop :=
  B.adjointGaugeBundle.ConnectionFamilyWithin n (fun t => (z t).A) s p x ∧
  (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin n (fun q : D × X => (z q.1).v q.2) (Prod.snd ⁻¹' s) (p, x)

def ConfigFamilyAt (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : D → Configuration X) (p : D)
    (x : X) : Prop :=
  B.ConfigFamilyWithin n z Set.univ p x

def ConfigFamilyOn (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : D → Configuration X)
    (s : Set X) : Prop :=
  ∀ p x, x ∈ s → B.ConfigFamilyWithin n z s p x

def ConfigFamily (B : Bundle X SpinGaugeGroup) (n : ℕ∞) (z : D → Configuration X) : Prop :=
  ∀ p x, B.ConfigFamilyAt n z p x

attribute [jet_goal z 2] ConfigFamilyWithin
attribute [jet_abbrev] ConfigFamilyAt ConfigFamilyOn ConfigFamily

variable {B : Bundle X SpinGaugeGroup} {n : ℕ∞} {z : D → Configuration X} {s : Set X} {p : D} {x : X}

theorem ConfigFamilyWithin.A (h : B.ConfigFamilyWithin n z s p x) :
    B.adjointGaugeBundle.ConnectionFamilyWithin n (fun p => (z p).A) s p x :=
  h.1

theorem ConfigFamilyWithin.v (h : B.ConfigFamilyWithin n z s p x) :
    (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin n (fun q : D × X => (z q.1).v q.2) (Prod.snd ⁻¹' s) (p, x) :=
  h.2

theorem ConfigFamilyWithin.mk
    (hA : B.adjointGaugeBundle.ConnectionFamilyWithin n (fun p => (z p).A) s p x)
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSectionWithin n (fun q : D × X => (z q.1).v q.2) (Prod.snd ⁻¹' s) (p, x)) :
    B.ConfigFamilyWithin n z s p x :=
  ⟨hA, hv⟩

theorem ConfigFamilyAt.A (h : B.ConfigFamilyAt n z p x) :
    B.adjointGaugeBundle.ConnectionFamilyAt n (fun p => (z p).A) p x :=
  h.1

theorem ConfigFamilyAt.v (h : B.ConfigFamilyAt n z p x) :
    (B.positiveSpinors.pull Prod.snd).SmoothSectionAt n (fun q : D × X => (z q.1).v q.2) (p, x) :=
  h.2

theorem ConfigFamilyAt.mk
    (hA : B.adjointGaugeBundle.ConnectionFamilyAt n (fun p => (z p).A) p x)
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSectionAt n (fun q : D × X => (z q.1).v q.2) (p, x)) :
    B.ConfigFamilyAt n z p x :=
  ⟨hA, hv⟩

theorem ConfigFamilyOn.A (h : B.ConfigFamilyOn n z s) :
    B.adjointGaugeBundle.ConnectionFamilyOn n (fun p => (z p).A) s :=
  fun p x hx => (h p x hx).1

theorem ConfigFamilyOn.v (h : B.ConfigFamilyOn n z s) :
    (B.positiveSpinors.pull Prod.snd).SmoothSectionOn n (fun q : D × X => (z q.1).v q.2) (Prod.snd ⁻¹' s) :=
  fun q hx => (h q.1 q.2 hx).2

theorem ConfigFamilyOn.mk
    (hA : B.adjointGaugeBundle.ConnectionFamilyOn n (fun p => (z p).A) s)
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSectionOn n (fun q : D × X => (z q.1).v q.2) (Prod.snd ⁻¹' s)) :
    B.ConfigFamilyOn n z s :=
  fun p x hx => ⟨hA p x hx, hv (p, x) hx⟩

theorem ConfigFamily.A (h : B.ConfigFamily n z) :
    B.adjointGaugeBundle.ConnectionFamily n (fun p => (z p).A) :=
  fun p x => (h p x).1

theorem ConfigFamily.v (h : B.ConfigFamily n z) :
    (B.positiveSpinors.pull Prod.snd).SmoothSection n (fun q : D × X => (z q.1).v q.2) :=
  fun q => (h q.1 q.2).2

theorem ConfigFamily.mk
    (hA : B.adjointGaugeBundle.ConnectionFamily n (fun p => (z p).A))
    (hv : (B.positiveSpinors.pull Prod.snd).SmoothSection n (fun q : D × X => (z q.1).v q.2)) :
    B.ConfigFamily n z :=
  fun p x => ⟨hA p x, hv (p, x)⟩

end Yamabe.Manifolds.Bundle

end

end OAI
