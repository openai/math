module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics

/-!
# Conditioning at one site

*Arithmetic estimates* H3e. Supplement: cold conditional entropy, also hot
pointwise version. Credits manuscript and project.
See RayIdeal, RayCrosier.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioning

open Real Equiv
open scoped Alphabet

variable [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  (K : Region) (e : Y ≃ (I → Word K)) (p : Perm (X × Y)) (c : ℤ)

/-- Claim on the two entropy values (full and high external). -/
structure Spring (K : Region) (I : Type) [Fintype I]
    (c : ℤ) (b f h : ℝ) : Prop where
  full : width (I → Word K) - b ≤ f
  loss : f ≤ h + width (I → Word (K.low c))
  gain : width (I → Word (K.high c)) - b ≤ h
  upper : h ≤ width (I → Word (K.high c))

/-- The high external reading. -/
def high (z : X × Y) := (cutExt K e c z.2).2

/-- Kernel bound quantity. -/
def size (K : Region) (M : Matrix I I ℤ) : ℕ :=
  Nat.card (stamp K M).ker

/-- Compatibility under swapping which of the two readings we condition on. -/
structure Back (h : X × Y → A) (p : Perm (X × Y)) : Prop where
  sameLaw : (unif _).map h = (unif _).map (h ∘ p)
  symmetry : (unif _).CE (h ∘ p) h = (unif _).CE h (h ∘ p)

/-- Regroup input Y so the second component is revealed. -/
def observe {V T : Type} (s : Y ≃ V × T) (z : X × Y) :=
  (s z.2).2

/-- Input given t, in original coordinates. -/
def given {V T : Type} (s : Y ≃ V × T) (t : T) (z : X × V) : X × Y :=
  (z.1, s.symm (z.2,t))

structure Details (M : Matrix I I ℤ) : Prop where
  full : Back Prod.snd p
  back : Back (high K e c) p
  mean {V T : Type} [Alphabet V] [Alphabet T] (s : Y ≃ V × T) :
    Spring K I c (log (size K M))
      ((unif _).CE (Prod.snd ∘ p) (observe s))
      ((unif _).CE (high K e c ∘ p) (observe s))
  pointwise {V T : Type} [Alphabet V] [Alphabet T] (s : Y ≃ V × T) (t : T) :
    Spring K I c (log (size K M))
      (shannon (Prod.snd ∘ p ∘ given s t))
      (shannon (high K e c ∘ p ∘ given s t))

def hotInput (x : X) (h : I → Word (K.high c)) (l : I → Word (K.low c)) : X × Y :=
  (x, (cutExt K e c).symm (l,h))

structure Laws [DecidableEq I] (m : X ≃ (I → Word K) × A) : Prop where
  bound (M : Matrix I I ℤ) (hne : M.det ≠ 0) :
    0 < size K M ∧ size K M ≤ M.det.natAbs
  cold (M : Matrix I I ℤ) (hc : CrossCold K m e p M) : Details K e p c M
  shear (M : Matrix I I ℤ) (hc : IsShear K m e p M) :
    (unif _).CE (high K e c ∘ p) Prod.snd =
      (unif _).CE (high K e c) (Prod.snd ∘ p)
  hot (N : ℕ) (hm : Made true K m e p N)
      {U : Type} (f : X × Y → U) (hf : Refines f (Prod.fst ∘ p)) (x : X) (h : I → Word (K.high c)) :
    width (I → Word (K.low c)) - shannon (f ∘ hotInput K e c x h) ∈ Set.Icc 0 (log N)

/-- Conditional entropy facts. -/
def Claims : Prop := ∀ [Digit] {I X Y A : Type} [Fintype I] [Alphabet X] [Alphabet Y]
  (K : Region) (e : Y ≃ (I → Word K)) (p : Perm (X × Y)) (c : ℤ) [DecidableEq I]
  (m : X ≃ (I → Word K) × A), Laws K e p c m

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.SiteConditioning
