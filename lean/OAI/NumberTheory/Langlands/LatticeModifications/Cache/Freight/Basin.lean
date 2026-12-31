module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Line
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Spray
public import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct

/-! Canonical lanes on each slot. Basis criterion: Hardy through joint. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open Cuisine Tide

variable [Serre.Available.{0}]
variable (s : PIT.Station I) (L : Lamps M) (A B : Finset ℕ)

abbrev Boats (x : Qty) := Swarm (M := M) (s.onSlots A) x

structure Keel : Prop where
  peeler : Peeler s L A B
  hardy {x y : Qty} {p q r} {f : Tape M p q} :
    Boats s A x p → Boats s A x q → Boats s B y r →
    (mealMap s.U L f).IsIso →
    Hardy (s.onSlots A) L f →
      Hardy s L (f.wr r) ∧ Hardy s L (f.wl r)

structure Basin : Prop where
  bright : Bright L
  left : Keel s L A B
  right : Keel s L B A

variable {s L A B}

namespace Basin
variable (b : Basin s L A B) {x y : Qty} {p q r : Batch M.N}
include b

theorem symm : Basin s L B A := ⟨b.bright,b.right,b.left⟩

theorem harbor : Harbor s.U M A B := ⟨b.left.peeler.solo,b.left.peeler.sep⟩

abbrev lane (b : Basin s L A B) (x : Qty) : Lane s.U A (M := M) where
  node := Boats s A x
  port h := ⟨h.toShoal.staysSlots, trim b.bright (b.left.peeler.cal.choose_spec.hasRoom h)⟩
  ok := Hardy (s.onSlots A) L

theorem tandem (d : Bool) (h : Boats s A x p) (k : Boats s B y q) :
    Tandem s L A B (x+y) (joint d p q) := by
  cases d
  · exact b.left.peeler.mul b.right.peeler h k
  · rw [add_comm]
    exact (b.right.peeler.mul b.left.peeler k h).symm

theorem static_hardy (d : Bool) {f : Tape M p q} (h : (b.lane x).Edge L f)
    (k : Boats s B y r) : Hardy s L (static d f r) :=
  let a := b.left.hardy h.left h.right k h.paid h.ok
  match d with
  | false => a.1
  | true => a.2

theorem dyn_hardy (d : Bool) {g : Tape M p q} (h : Boats s A x r)
    (k : (b.symm.lane y).Edge L g) : Hardy s L (dyn d r g) :=
  let a := b.right.hardy k.left k.right h k.paid k.ok
  match d with
  | false => a.2
  | true => a.1

end Basin

namespace Tube

variable {T : Type} {l : Filter T} {H : Heart}
variable (a : Tube l H M) (d : Bool) (s : PIT.Station I)

abbrev st : PIT.Station I := { s with U := a.U }

abbrev seaChart (A B : Finset ℕ) (c : T → Qty) : a.Chart where
  E _ p q g := ∃ f : Tape M p q, Hardy (a.st s) a.lamps f ∧ mealMap a.U a.lamps f = g
  P t := Tandem (a.st s) a.lamps A B (c t)

abbrev canal (b : Basin (a.st s) a.lamps A B) (x : Qty) (y : T → Qty) : a.Canal d where
  A := A
  B := B
  harbor := b.harbor
  bright := b.bright
  stationary := b.lane x
  moving t := b.symm.lane (y t)
  chart := a.seaChart s A B (fun t => x + y t)
  cross _ {_ _ _ _} h k :=
    ⟨b.tandem d h.left k, b.tandem d h.right k,
      b.harbor.static_iso ((b.lane _).port h.left) ((b.symm.lane _).port k)
        b.bright d ((b.lane _).port h.right) h.paid,
      _, b.static_hardy d h k, rfl⟩
  along _ {_ _ _ _} h k :=
    ⟨b.tandem d h k.left, b.tandem d h k.right,
      b.harbor.dyn_iso ((b.lane _).port h) ((b.symm.lane _).port k.left)
        b.bright d ((b.symm.lane _).port k.right) k.paid,
      _, b.dyn_hardy d h k, rfl⟩

