module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Weak
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.Param.FactorDefs
public import OAI.NumberTheory.Langlands.Param.TimeTrivial

/-!
# Lifting and selection

Even before the weak forward theorem, on representations known to
be liftable the correspondence has good properties (simplicity,
selection, isometry). Stability of the image under positive operations
needs no lifting hypothesis. The key selection step of P8 parity:
from the weak forward theorem we can take arbitrary summands as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup

variable [PeriodRings] {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

variable (K e ι)

class LiftRules : Prop where
  satake {X : _} : Liftable K e ι X → Satake ι X (aut K e ι X)
  simple_iff {X : _} : Liftable K e ι X → ((aut K e ι X).Simple ↔ X.Simple)
  timeTrivial {X : _} : Liftable K e ι X → ∀ {w : ℤ}, X.HasWeight ι w →
    ((aut K e ι X).twist ((w:ℂ)/2)).TimeTrivial
  homDim {X Y : _} : Liftable K e ι X → Liftable K e ι Y →
    X.Semisimple → Y.Semisimple →
    (aut K e ι X).homDim (aut K e ι Y) = X.homDim Y
  select {X : _} : Liftable K e ι X → ∀ {Q : Param (ZF K e)}, Q ≤ aut K e ι X → AutImage ι Q

  semisimple {P : Param (ZF K e)} : AutImage ι P →
    ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ X.Semisimple ∧ Satake ι X P
  zero : AutImage ι (0 : Param (ZF K e))
  one : AutImage ι (1 : Param (ZF K e))
  add {P Q : Param (ZF K e)} : AutImage ι P → AutImage ι Q → AutImage ι (P + Q)
  mul {P Q : Param (ZF K e)} : AutImage ι P → AutImage ι Q → AutImage ι (P * Q)
  dual {P : Param (ZF K e)} : AutImage ι P → AutImage ι P.dual
  twist {P : Param (ZF K e)} : AutImage ι P → ∀ n : ℤ, AutImage ι (P.twist n)
  res {P : Param (ZF K e)} : AutImage ι P →
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e e'),
      AutImage ι (P.comp a.map)
  ind {P : Param (ZF K e)} : AutImage ι P →
    ∀ {E : Type} [Field E] [NumberField E] {e' : ClosureHom ℚ E} (a : MotionArc K e' e),
      AutImage ι (P.ind a.map)

class LiftAPI : Prop where
  rules : ∀ {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ), LiftRules K e ι

attribute [instance] LiftAPI.rules

variable {K e ι} [LiftAPI K]

namespace Liftable

export LiftRules (satake simple_iff timeTrivial homDim select)

lemma autImage (h : Liftable K e ι X) : AutImage ι (aut K e ι X) :=
  ⟨X,h.geometric,h.satake⟩

lemma timeTrivial_zero (h : Liftable K e ι X) (hw : X.HasWeight ι 0) :
    (aut K e ι X).TimeTrivial := by
  simpa using h.timeTrivial hw

end Liftable

namespace AutImage

export LiftRules (zero one add mul dual twist res ind semisimple)

lemma pow (h : AutImage ι P) (n : ℕ) : AutImage ι (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma natCast (n : ℕ) : AutImage ι (n : Param (ZF K e)) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add one

variable [SatakeAPI K]

lemma of_le [Weak K] (h : AutImage ι P) (hle : Q ≤ P) : AutImage ι Q := by
  obtain ⟨X,hx,H⟩ := h
  rw [← H.aut_eq] at hle
  exact (Weak.lift K e ι hx).select hle

lemma simple [Weak K] (h : AutImage ι P) (hs : P.Simple) :
    ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ X.Simple ∧ Satake ι X P := by
  obtain ⟨X,hx,H⟩ := h
  rw [← H.aut_eq] at hs
  exact ⟨X,hx,(Weak.lift K e ι hx).simple_iff.mp hs,H⟩

lemma of_le_rat [WeakBase K] {e : ClosureHom ℚ ℚ} {P Q : Param (ZF K e)}
    (h : AutImage ι P) (hu : P.Unitary) (hle : Q ≤ P) : AutImage ι Q := by
  obtain ⟨X,hx,H⟩ := h
  rw [← H.aut_eq] at hle
  exact (WeakBase.rat K e hx ((H.hasWeight_iff 0).mp (by simpa))).select hle

lemma simple_rat [WeakBase K] {e : ClosureHom ℚ ℚ} {P : Param (ZF K e)}
    (h : AutImage ι P) (hu : P.Unitary) (hs : P.Simple) :
    ∃ X : FRep (QpBar p) (AbsGal ℚ), X.Geometric ∧ X.Simple ∧ Satake ι X P := by
  obtain ⟨X,hx,H⟩ := h
  rw [← H.aut_eq] at hs
  exact ⟨X,hx,(WeakBase.rat K e hx ((H.hasWeight_iff 0).mp (by simpa))).simple_iff.mp hs,H⟩

end AutImage

variable (K e ι)

lemma satake [Weak K] (h : X.Geometric) : Satake ι X (aut K e ι X) :=
  (Weak.lift K e ι h).satake

lemma aut_simple_iff [Weak K] (h : X.Geometric) :
    (aut K e ι X).Simple ↔ X.Simple :=
  (Weak.lift K e ι h).simple_iff

end OAI.NumberTheory.Langlands.GaloisReciprocity
