module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WP

/-!
# Squeeze certificates on panels

Inductive positive generation. Like PIT's `Squeeze`, but the rules are measured
in gear expenses, have strong detection clauses, and are designed for stability
under tensoring with a spectator panel on a disjoint slot.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply
open scoped Ac

namespace Holders

variable {I : Type} {M : Machine I} {p : Lamps M} (h : Holders p)
variable (s : Station I)

set_option backward.isDefEq.respectTransparency.types false in
/-- Operation respects a plaque. -/
def Pay (x : Qty) (P Q : h.Panel) {Y} {E : Battery M} (f : StepOp Y E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m Y →
    (h.cash s m).Light
      (fun i => (h i).c.map (f.act i (A i) (A i ∪ Y i)) (P.wr i (A i) (E i)))
      (Q.withWr (fun i => A i ∪ Y i) E)

/-- Simultaneous pullback detector, in the strong sense. -/
def Pull (x : Qty) (P Q : h.Panel) {n} {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Prop :=
  ∀ A m, OrdMark s x A m → Fits s A m (full Y) →
    h.Detects (h.cash s m) (fun j i => M.V i (A i ∪ Y j i) ⊗ₒ E i) (P.withWr A E)
      (fun j i => (f j).act i (A i) (A i ∪ Y j i))
      (fun j => Q.withWr (fun i => A i ∪ Y j i) E)

def Raises (x y : Qty) (P Q R S : h.Panel) {k} (Y : Fin k → I → Tokens) : Prop :=
  ∃ (E : Battery M) (f : ∀ j, StepOp (Y j) E), RankOne M s.U E ∧
    (∀ j, h.Pay s x P R (f j)) ∧ h.Pull s y Q S f

set_option backward.isDefEq.respectTransparency.types false in
/-- Generation: at full block, covered by moves from immediate predecessors,
modulo one period on the target itself. -/
def Generates (x : Qty) (P Q : h.Panel) {n} {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) : Prop :=
  (∀ᶠ i in s.U.f, (h i).alpha ((h i).width * 1) = (p i).τ) ∧
  ∀ A m, OrdMark s x A m → Fits s A m (full Y) →
    let q := Q.withWr (fun i => A i ∪ full Y i) E
    (h.cash s m).Light q
      (fun i => h.push 1 q i ⊔ Finset.univ.sup fun j =>
        (h i).c.map ((f j).act i (A i ∪ partialAt Y j i) (A i ∪ full Y i))
          (P.wr i (A i ∪ partialAt Y j i) (E i)))

def Peeling (x y : Qty) (P Q R S R' S' : h.Panel) (w : Qty) (k n : ℕ) : Prop :=
  ∀ Y : Fin k → Fin (n+1) → I → Tokens, (∀ j, Block s w (Y j)) →
    (∀ᶠ i in s.U.f, Pairwise (fun j l => Disjoint (full (Y j) i) (full (Y l) i))) →
    h.Raises s x y P Q R S (fun j => full (Y j)) ∧
    ∀ j, ∃ (E : Battery M) (f : ∀ t, StepOp (Y j t) E), RankOne M s.U E ∧
      h.Generates s x R' R f ∧ ∀ t, h.Pay s (y + n • w) S' S (f t)

/-- Inductive certificate. For display in a partial holder, intermediate
panels on which a rule relies are required to be salable; one uses the
conclusion also on salable panels. -/
inductive Weeds : Qty → Qty → h.Panel → h.Panel → Prop
 | top {x y P} : Weeds x y P ⊤
 | mono {x y P Q} (R S : h.Panel) :
     R.Sal s.U → S.Sal s.U → h.Below s x P R → h.Below s y S Q →
     Weeds x y R S → Weeds x y P Q
 | limit {x y P Q} (R S : ℝ → h.Panel) :
     (∀ δ > 0, (R δ).Sal s.U ∧ h.UpTo s x P (R δ) δ) →
     (∀ δ > 0, (S δ).Sal s.U ∧ h.UpTo s y (S δ) Q δ) →
     (∀ δ > 0, Weeds x y (R δ) (S δ)) →
     Weeds x y P Q
 | raise {x y P Q w} (k : ℕ) (R S : h.Panel) :
     R.Sal s.U → S.Sal s.U →
     StepWidth s w →
     (∀ Y, Block s w (n := k) Y → h.Raises s x y P Q R S Y) →
     Weeds (x + w) (y + w) R S →
     Weeds x y P Q
 | peel {x y P Q w} (k n : ℕ) (R S R' S' : h.Panel) :
     R.Sal s.U → S.Sal s.U → R'.Sal s.U → S'.Sal s.U →
     StepWidth s w →
     h.Peeling s x y P Q R S R' S' w k n →
     Weeds (x + n • w) (y + n • w) R' S' →
     Weeds x y P Q

/-- Repeated peel certificate for a ray. -/
structure Sprout (P : ℚ → h.Panel) (β : ℚ) : Prop where
  nonneg : 0 ≤ β
  lt_one : β < 1
  sal : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → (P r).Sal s.U
  zero : ∀ y, s.F.White y → h.Below s y ⊤ (P 0)
  close : ∀ y, s.F.White y → ∀ δ, 0 < δ → ∃ n : ℕ, h.UpTo s y (P (1-β^n)) (P 1) δ
  step : ∀ (r a : ℚ), 0 < r → r ≤ 1 → 0 ≤ a → a ≤ r * β → ∀ x y,
    s.F.White x → s.F.White y →
    ∃ k n w, StepWidth s w ∧
      h.Peeling s x y (P r) (P (r-a)) (P r) (P (r-a)) (P (r * β)) (P (r * β - a)) w k n

/-- Lease by this peel criterion, on all positive widths. -/
structure Green (P : h.Panel) : Prop where
  sal : P.Sal s.U
  dense : ∀ x, s.F.White x → h.Dense s x P
  weeds : ∀ x y, s.F.White x → s.F.White y → h.Weeds s x y P P

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
