module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.LensGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Row

/-!
# Horizontal branch comparison of ordinary payer tests

A row compares by exact lens and grading. Ordinary plates are supplied
on plain words in the kit. "Rows" are matching witnesses even with spectators.
For motions, witnesses are passive, only up to row-germ agreement
(the lens need not be invariant under changing the wires at a small set).

The application is transfer of payment and cube estimates back along
specialization, not the forward direction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I J : Type} {s : Station I} {t : Station J}
variable {M : Machine I} {N : Machine J}

/-- Branched coefficient comparison between two stations. -/
structure Dock (s : Station I) (t : Station J) (b : s.U.Branch t.U)
    (p : Lamps M) (q : Lamps N) where
  good : I → Prop
  lens i : good i → Lens (p i).eye (b.over i) (fun j => (q j).eye)
  grade i h : (lens i h).Grade (M.R i) N.R

namespace Dock

variable {b : s.U.Branch t.U} {p : Lamps M} {q : Lamps N} (d : Dock s t b p q)

/-- Lamp normalization and acceptance of repeated ordinary tests. -/
structure Safe : Prop where
  good : ∀ᶠ i in s.U.f, d.good i
  oldLamp : ∀ᶠ i in s.U.f,
    (p i).Good ∧ (∀ X, (p i).τ.app X = 0) ∧ (p i).unit = 1
  newLamp : ∀ᶠ j in t.U.f,
    (q j).Good ∧ (∀ X, (q j).τ.app X = 0) ∧ (q j).unit = 1
  face : s.F = t.F
  pad : s.pad ≤ t.pad
  batch : t.batch ≤ s.batch
  trim : ∀ A, s.trim A → t.trim (A ∘ b.base)
  kit : ∀ᶠ j in t.U.f, s.K (b.base j) ≤ t.K j
  scale : ∀ {x A m}, OrdMark s x A m → ∃ C : ℝ, ∀ᶠ j in t.U.f,
    t.unit (m ∘ b.base) j ≤ C * s.unit m (b.base j)

/-- Matching ordinary plate evaluations. -/
def Rows (P : Plate p) (Q : Plate q) : Prop :=
  ∀ᶠ i in s.U.f, ∀ h : d.good i, ∀ A : Tokens, A ⊆ (s.K i).tokens →
    A.Fits s.F → A.Plain →
    let x := (d.grade i h).v (deg A)
    Row (p i) (b.over i) q (d.lens i h) x (P.cut i A) (fun j => Q.cut j A)

variable {n : ℕ} {E : Battery M} {E' : Battery N}

/-- Passive comparison of a list of steps with common battery. -/
def Signs {α : Type} {Y : α → I → Tokens}
    (f : ∀ a, StepOp (Y a) E) (g : ∀ a, StepOp (Y a ∘ b.base) E') : Prop :=
  ∀ᶠ i in s.U.f, ∀ h : d.good i,
    ∃ (T : Battery N) (v : (d.lens i h).Cross (E i) T)
      (u : ∀ a, StepOp (fun _ => Y a i) T),
      (∀ a, (d.lens i h).Pas v ((d.lens i h).tensor ((d.grade i h).v (deg (Y a i))) v)
          ((f a).val i) (fun j => (u a).val j)) ∧
      ∀ᶠ j in (b.over i).f, T j = E' j ∧ ∀ a, HEq ((u a).val j) ((g a).val j)

structure Version {D : Type} (c : Duplex p D) (c' : Duplex q D) : Prop where
  zone : c.zone = c'.zone
  cut : ∀ a h, d.Rows (c.cut a h) (c'.cut a h)

/-- API for pullback of payment and cash estimates. -/
structure WalkLaw : Prop where
  kerSafe : d.Safe
  rowsTop : d.Rows ⊤ ⊤
  rowsBot : d.Rows ⊥ ⊥

  pay {α : Type} {Y : α → I → Tokens} {E : Battery M} {E' : Battery N}
    {f : ∀ a, StepOp (Y a) E} {g} {a : α} {x : Qty} {P Q P' Q'} :
    d.Signs (E' := E') f g →
    Allowed s.U s.K s.F (Y a) → (∀ᶠ i in s.U.f, (Y a i).Plain) →
    d.Rows P P' → d.Rows Q Q' →
    OrdPay t x P' Q' (g a) → OrdPay s x P Q (f a)
  ks {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {E' : Battery N}
    {f : ∀ a, StepOp (Y a) E} {g} {x : Qty} {P Q P' Q'} :
    d.Signs (E' := E') f g →
    (∀ a, Allowed s.U s.K s.F (Y a)) → (∀ a, ∀ᶠ i in s.U.f, (Y a i).Plain) →
    (∀ v, d.Rows (P v) (P' v)) → (∀ v, d.Rows (Q v) (Q' v)) →
    OrdKS t x P' Q' g → OrdKS s x P Q f
  walks {n : ℕ} {D ι : Type} [AddCommGroup D] {c : Duplex p D} {c'} {h : Heading D ι}
    {Y : Fin n → I → Tokens} {E : Battery M} {E' : Battery N}
    {f : ∀ a, StepOp (Y a) E} {g} {w : Qty} {a : D} :
    d.Version c c' → d.Signs (E' := E') f g →
    (∀ j, Allowed s.U s.K s.F (Y j)) →
    WalksFee t c' h w a g → WalksFee s c h w a f

end Dock

/-- Pullback is available across any safe dock. -/
def DockLaw : Prop :=
  ∀ {I J : Type} {s : Station I} {t : Station J} {M : Machine I} {N : Machine J}
    {b : s.U.Branch t.U} {p : Lamps M} {q : Lamps N} (d : Dock s t b p q),
    d.Safe → d.WalkLaw

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
