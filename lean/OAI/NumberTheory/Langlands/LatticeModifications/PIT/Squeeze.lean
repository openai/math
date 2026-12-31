module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Squeezing

The application in the positive interface:

Suppose `Squeeze s x y P Q` where x,y are positive widths (`s.F.White`),
and P, Q are ordinary plates. Under foundational hypotheses on the station
(supplying slower steps) and positive tests, this is a certificate that **all
raw matrices**, at positive marked packets of widths x→y, preserve the cuts
(extended to signed packets).

This file specifies the certificates. Rules only involve ordinary marks. The key
peeling rule: P→Q by adjoining some fresh steps, detecting on Q; and then on the
enlarged words covering the source plate by predecessors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type} {M : Machine I} {p : Lamps M}

def StepWidth (s : Station I) (w : Qty) : Prop :=
  s.F.supports w ∧ 0 ≤ w

/-- A block of chunks of steps. -/
structure Block (s : Station I) (w : Qty) {n : ℕ} (Y : Fin n → I → Tokens) : Prop where
  steps : ∀ j, Steps s w (Y j)
  disj : ∀ᶠ i in s.U.f, Pairwise (fun j k => Disjoint (Y j i) (Y k i))

def full {n : ℕ} (Y : Fin n → I → Tokens) (i : I) : Tokens :=
  Finset.univ.biUnion (fun j => Y j i)

def partialAt {n : ℕ} (Y : Fin n → I → Tokens) (j : Fin n) (i : I) : Tokens :=
  (Finset.univ.erase j).biUnion (fun k => Y k i)

variable (s : Station I)

/-- Detector to raise the width. -/
def Raise (x y : Qty) (P Q R S : Plate p) (Y : I → Tokens) : Prop :=
  ∃ (E : Battery M) (f : StepOp Y E), RankOne M s.U E ∧
    OrdPay s x P R f ∧ OrdPull s y Q S f

/-- Joint pullback detector. -/
def JointPull (x : Qty) (P Q : Plate p) {n : ℕ} {Y : Fin n → I → Tokens}
    {E : Battery M} (f : ∀ j, StepOp (Y j) E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m (full Y) →
    Ble s p m
      (fun i => Finset.univ.inf fun j =>
        (f j).pull Q i (A i) (A i ∪ Y j i))
      (fun i => P.wr i (A i) (E i))

def JointRaise (x y : Qty) (P Q R S : Plate p) {n : ℕ}
    (Y : Fin n → I → Tokens) : Prop :=
  ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
    (∀ j, OrdPay s x P R (f j)) ∧ JointPull s y Q S f

/-- Generation: at full chunks Y over width x, plate R covered by P on each
immediate predecessor (sum of images). -/
def Generate (x : Qty) (P R : Plate p) {n : ℕ} {Y : Fin n → I → Tokens}
    {E : Battery M} (f : ∀ j, StepOp (Y j) E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m (full Y) →
    Ble s p m
      (fun i => R.wr i (A i ∪ full Y i) (E i))
      (fun i => Finset.univ.sup fun j =>
        (f j).push P i (A i ∪ partialAt Y j i) (A i ∪ full Y i))

/-- Inclusion up to a bound (slightly above a limit estimate). -/
def OrdLEUpTo (x : Qty) (P Q : Plate p) (δ : ℝ) : Prop :=
  ∀ A m, OrdMark s x A m → ∀ᶠ i in s.U.f,
    (p i).ν ((P.cut i (A i)).defect (Q.cut i (A i))) / s.unit m i ≤ δ

/-- Data for one peeling step: k raisers, each formed of n+1 chunks. -/
def Peels (x y : Qty) (P Q R S R' S' : Plate p) (w : Qty) (k n : ℕ) : Prop :=
  ∀ Y : Fin k → Fin (n+1) → I → Tokens, (∀ j, Block s w (Y j)) →
    (∀ᶠ i in s.U.f, Pairwise (fun j l => Disjoint (full (Y j) i) (full (Y l) i))) →
    JointRaise s x y P Q R S (fun j => full (Y j)) ∧
    ∀ j, ∃ (E : Battery M) (f : ∀ t, StepOp (Y j t) E), RankOne M s.U E ∧
      Generate s x R' R f ∧ ∀ t, OrdPay s (y + n • w) S' S (f t)

abbrev Scalars (p : Lamps M) := ∀ i, Scalar (p i).C

def Plate.push (P : Plate p) (a : Scalars p) : Plate p :=
  fun i A => ((a i).app _).push (P.cut i A)

def Plate.pull (P : Plate p) (a : Scalars p) : Plate p :=
  fun i A => ((a i).app _).pull (P.cut i A)

def Compat (a : Scalars p) := ∀ᶠ i in s.U.f, (p i).Compatible (a i)

/-- Squeeze certificate (used with white widths). -/
inductive Squeeze : Qty → Qty → Plate p → Plate p → Prop
 | top {x y P} : Squeeze x y P ⊤
 | bot {x y Q} : Squeeze x y ⊥ Q
 | mono {x y P Q R S} :
     OrdLE s x R P → Squeeze x y P Q → OrdLE s y Q S → Squeeze x y R S
 | sup {x y P Q R} : Squeeze x y P Q → Squeeze x y R Q → Squeeze x y (P ⊔ R) Q
 | inf {x y P Q R} : Squeeze x y P Q → Squeeze x y P R → Squeeze x y P (Q ⊓ R)
 | limit {x y P Q} (R S : ℝ → Plate p) :
     (∀ δ > 0, OrdLEUpTo s x P (R δ) δ) →
     (∀ δ > 0, OrdLEUpTo s y (S δ) Q δ) →
     (∀ δ > 0, Squeeze x y (R δ) (S δ)) →
     Squeeze x y P Q
 | push {x y P Q} (a : Scalars p) : Compat s a →
     Squeeze x y P Q → Squeeze x y (P.push a) (Q.push a)
 | pull {x y P Q} (a : Scalars p) : Compat s a →
     Squeeze x y P Q → Squeeze x y (P.pull a) (Q.pull a)
 | raisePack {x y P Q R S w} (k : ℕ) :
     StepWidth s w →
     (∀ Y, Block s w (n := k) Y → JointRaise s x y P Q R S Y) →
     Squeeze (x + w) (y + w) R S →
     Squeeze x y P Q
 | peelPack {x y P Q R S R' S' w} (k n : ℕ) :
     StepWidth s w →
     Peels s x y P Q R S R' S' w k n →
     Squeeze (x + n • w) (y + n • w) R' S' →
     Squeeze x y P Q

/-- Ray of coupons with self-reproducing peeling data.

For the unary Pillar application: an affordable ray. Take `n` the
dimension (or a higher slot count), β=n/(n+1), and peel by n+1
increments, each paying (1−β)r. Outer detector pays zero.
-/
structure Peelable (P : ℚ → Plate p) (β : ℚ) : Prop where
  nonneg : 0 ≤ β
  lt_one : β < 1
  zero : ∀ y, OrdLE s y ⊤ (P 0)
  close : ∀ y δ, 0 < δ → ∃ n : ℕ, OrdLEUpTo s y (P (1-β^n)) (P 1) δ
  step : ∀ (r a : ℚ), 0 < r → r ≤ 1 → 0 ≤ a → a ≤ r * β → ∀ x y,
    ∃ (n : ℕ) (w : Qty), StepWidth s w ∧ ∀ Y, Block s w (n := n+1) Y →
      Raise s x y (P r) (P (r-a)) (P r) (P (r-a)) (full Y) ∧
      ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
         Generate s x (P (r * β)) (P r) f ∧
         ∀ j, OrdPay s (y + n • w) (P (r * β - a)) (P (r-a)) (f j)

/-- More general peeling criterion. -/
structure Growing (P : ℚ → Plate p) (β : ℚ) : Prop where
  nonneg : 0 ≤ β
  lt_one : β < 1
  base : ∀ (r : ℚ), 0 ≤ r → r ≤ 1 → ∀ x y, Squeeze s x y (P r) (P 0)
  close : ∀ y δ, 0 < δ → ∃ n : ℕ, OrdLEUpTo s y (P (1-β^n)) (P 1) δ
  step : ∀ (r a : ℚ), 0 < r → r ≤ 1 → 0 ≤ a → a ≤ r * β → ∀ x y,
    ∃ k n w, StepWidth s w ∧
      Peels s x y (P r) (P (r-a)) (P r) (P (r-a)) (P (r * β)) (P (r * β - a)) w k n

section
variable {s}
variable {x y w : Qty} {P Q R S R' S' : Plate p}

theorem jointRaise_one {Y : Fin 1 → I → Tokens} (h : Raise s x y P Q R S (Y 0)) :
    JointRaise s x y P Q R S Y := by
  obtain ⟨E,f,hr,hp,hl⟩ := h
  let g : ∀ j, StepOp (Y j) E := Fin.cases f (fun i => i.elim0)
  refine ⟨E,g,hr,Fin.forall_fin_one.mpr hp, ?_⟩
  intro A m ha fit
  have : full Y = Y 0 := by ext i; simp [full]
  rw [this] at fit
  simpa [g] using hl _ _ ha fit

theorem Squeeze.raise (hw : StepWidth s w)
    (h : ∀ Y, Steps s w Y → Raise s x y P Q R S Y)
    (ih : Squeeze s (x + w) (y + w) R S) : Squeeze s x y P Q :=
  .raisePack 1 hw (fun _ hY => jointRaise_one (h _ (hY.steps 0))) ih

theorem peels_one {n}
    (h : ∀ Y, Block s w (n := n+1) Y → Raise s x y P Q R S (full Y) ∧
      ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
        Generate s x R' R f ∧
        ∀ j, OrdPay s (y + n • w) S' S (f j)) :
    Peels s x y P Q R S R' S' w 1 n :=
  fun _ hY _ => ⟨jointRaise_one (h _ (hY 0)).1, fun j => (h _ (hY j)).2⟩

theorem Squeeze.peel (n : ℕ) (hw : StepWidth s w)
    (h : ∀ Y, Block s w (n := n+1) Y → Raise s x y P Q R S (full Y) ∧
      ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
        Generate s x R' R f ∧
        ∀ j, OrdPay s (y + n • w) S' S (f j))
    (ih : Squeeze s (x + n • w) (y + n • w) R' S') : Squeeze s x y P Q :=
  .peelPack 1 n hw (peels_one h) ih

end

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
