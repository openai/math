module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Basic
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-!
# Local presentations of period systems

Geometric period systems over an affine chart are described by a predicate
closed under tensor operations, subquotients, pullback, changes of Betti
frames, and gluing along principal opens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Function Matrix
open Filter Topology

variable {K : IntermediateField ℚ ℂ}

section

variable {A : Type} [CommRing A] [Algebra K A] {T : Type}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Lifting into a principal open. -/
def localizePoint (x : T → A →ₐ[K] ℂ) (f : A) (t : {t // x t f ≠ 0}) :
    Localization.Away f →ₐ[K] ℂ :=
  IsLocalization.Away.liftAlgHom _ (f := x t) (isUnit_iff_ne_zero.mpr t.2)

lemma localizePoint_algebraMap (x : T → A →ₐ[K] ℂ) (f : A) (t : {t // x t f ≠ 0}) (a : A) :
    localizePoint x f t (algebraMap A _ a) = x t a :=
  IsLocalization.Away.lift_eq (g := (x t).toRingHom) _ (isUnit_iff_ne_zero.mpr t.2) _

/-- An arrow respects both realizations and the Hodge data.
No condition about étale. -/
def RespectsPeriodRealizations (x : T → A →ₐ[K] ℂ) (X : T → RSys ⊤ HT n)
    (Y : T → RSys ⊤ HT m) (b : Matrix m n ℂ) (d : Matrix m n A) : Prop :=
  ∀ t, (X t).IsHom (Y t) b ∧ (X t).dR (Y t) b = d.map (x t)

end

/-- The type of predicates specifying primitive families. -/
structure PrimitivePeriodFamilies (K : IntermediateField ℚ ℂ) where
  accepts : ∀ {A : Type} [CommRing A] [Algebra K A]
    {T : Type} [TopologicalSpace T] {n : Type} [DecidableEq n] [Fintype n],
    (T → A →ₐ[K] ℂ) → (T → RSys ⊤ HT n) → Prop

/-- Local presentations of period systems. -/
inductive LocalPeriodPresentation (P : PrimitivePeriodFamilies K) :
    ∀ {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n],
      (T → A →ₐ[K] ℂ) → (T → RSys ⊤ HT n) → Prop
  | basic {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
      (h : P.accepts x X) : LocalPeriodPresentation P x X
  | tate {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      (x : T → A →ₐ[K] ℂ) : LocalPeriodPresentation P x (fun _ => archTate ⊤)
  | unit {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      (x : T → A →ₐ[K] ℂ) : LocalPeriodPresentation P x (fun _ => RSys.unit ..)
  | sum {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}
      (hx : LocalPeriodPresentation P x X) (hy : LocalPeriodPresentation P x Y) :
      LocalPeriodPresentation P x (fun t => (X t).sum (Y t))
  | tens {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}
      (hx : LocalPeriodPresentation P x X) (hy : LocalPeriodPresentation P x Y) :
      LocalPeriodPresentation P x (fun t => (X t).tens (Y t))
  | dual {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
      (hx : LocalPeriodPresentation P x X) : LocalPeriodPresentation P x (fun t => (X t).dual)
  | sub {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}
      (hy : LocalPeriodPresentation P x Y) {b : Matrix m n ℂ} {d : Matrix m n A}
      (h : RespectsPeriodRealizations x X Y b d) (hinj : Injective b.mulVec)
      (hleft : ∃ e : Matrix n m A, e * d = 1) :
      LocalPeriodPresentation P x X
  | quot {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n} {Y : T → RSys ⊤ HT m}
      (hx : LocalPeriodPresentation P x X) {b : Matrix m n ℂ} {d : Matrix m n A}
      (h : RespectsPeriodRealizations x X Y b d) (hsur : Surjective b.mulVec)
      (hright : ∃ e : Matrix n m A, d * e = 1) :
      LocalPeriodPresentation P x Y
  | pull {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
      (hx : LocalPeriodPresentation P x X)
      {B : Type} [CommRing B] [Algebra K B] {S : Type} [TopologicalSpace S]
      (g : A →ₐ[K] B) {f : S → T} {y : S → B →ₐ[K] ℂ}
      (hc : Continuous f) (he : ∀ s, x (f s) = (y s).comp g) :
      LocalPeriodPresentation P y (fun s => X (f s))
  | branch {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
      (hx : LocalPeriodPresentation P x X)
      {S : Type} [TopologicalSpace S] {y : S → A →ₐ[K] ℂ} {Y : S → RSys ⊤ HT n}
      (loc : ∀ s, ∃ (f : S → T) (b : GL n ℂ), ContinuousAt f s ∧ IsRationalPoint ℚ b ∧
        ∀ᶠ r in 𝓝 s, x (f r) = y r ∧ Y r = (X (f r)).changeFrames b 1) :
      LocalPeriodPresentation P y Y
  | glue {A : Type} [CommRing A] [Algebra K A] {T : Type} [TopologicalSpace T]
      {n : Type} [DecidableEq n] [Fintype n]
      {x : T → A →ₐ[K] ℂ} {X : T → RSys ⊤ HT n}
      (s : Set A) (cover : Ideal.span s = ⊤)
      (h : ∀ f ∈ s, LocalPeriodPresentation P (localizePoint x f) (fun t => X t)) :
      LocalPeriodPresentation P x X

end OAI.NumberTheory.Transcendence.IteratedPeriods
