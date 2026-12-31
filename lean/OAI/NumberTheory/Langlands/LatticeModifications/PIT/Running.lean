module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tackle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Payload.Paint

/-!
# Running a cargo update by coins

Reset cargo using coin payments, one per index. At each state this is
a spar through the chest; push cell prices individually; damage sums
with ballast weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

section
variable {B : Bench} {J : Type} [Fintype J]
variable {X Y D : J → B.N} {x y : B.N}

theorem Lamp.gap_bot (p : Lamp B) {X : p.C} (U : Sb X) : p.gap U ⊥ = p.ν U.obj := by
  rw [p.gap_right, Mor.pull_bot,U.incl_monic.ker]
  exact le_antisymm (p.ν_epic (Sb.proj_epic _)) (p.ν_monic
    (Mor.monic_iff_ker.mpr (Sb.ker_proj _)))

theorem Lamp.damage_gap (p : Lamp B) (f : B.Arr x y) :
    p.damage f = p.gap ((p.eye.map f).pull ⊥) ⊥ + p.gap ⊤ ((p.eye.map f).push ⊤) := by
  rw [p.gap_bot,p.gap_top,Mor.pull_bot,Mor.push_top]
  rfl

theorem Chest.damage_broadcast (a : Chest B X D x) (b : Chest B Y D y)
    {p : Lamp B} (l : p.Full) (f : ∀ j, B.Arr (X j) (Y j)) :
    p.damage (a.broadcast b f) = ∑ j, p.damage (f j) * B.rank (D j) := by
  simp only [p.damage_gap]
  rw [← a.bot l, ← b.bot l, ← a.top l, ← b.top l,
    (a.signal_broadcast b p f).push l, (a.signal_broadcast b p f).pull l,
    a.gap l, b.gap l]
  simp only [add_mul,Finset.sum_add_distrib]

end

variable {I : Type} {M : Machine I} {a : RigSkiff M}

/-- Cargo update, specified by slips (need not be valid). -/
structure Running (a : RigSkiff M) where
  slip (i : I) : a.idx i → Slip M i

namespace Running

variable (r : Running a)

def start : RigSkiff M where
  idx := a.idx
  cargo i j := (r.slip i j).root
  ballast := a.ballast
  mark := a.mark

def cost (i : I) (Z) (j) :=
  put M i (r.start.load i Z j) _ (a.load i Z j) (r.slip i j).fee

def spar : Spar r.start a where
  arr i Z := (r.start.box i Z).broadcast (a.box i Z) (r.cost i Z)

def tackle : Tackle a := ⟨r.start,r.spar⟩

theorem damage {p : Lamps M} (i) (l : (p i).Full) (Z) :
    (p i).damage (r.spar.arr i Z) =
      ∑ j, (p i).damage (r.cost i Z j) * (M.bench i).rank (a.ballast i j) :=
  (r.start.box i Z).damage_broadcast _ l _

theorem pushes {p : Lamps M} (i) (l : (p i).Full) (Z) (U) :
    (r.spar.watch p i Z).push ((r.start.box i Z).carry (p i) U) =
      (a.box i Z).carry (p i) fun j => ((p i).eye.map (r.cost i Z j)).push (U j) :=
  ((r.start.box i Z).signal_broadcast _ _ _).push l _

theorem price {p : Lamps M} (i) (l : (p i).Full) (P : Plate p) :
    r.tackle.price P i =
      (a.box i ∅).carry (p i) fun j => P.signed i (a.load i ∅ j) (r.slip i j) := by
  refine (r.pushes i l ∅ (fun j => P.cut i (r.start.load i ∅ j))).trans ?_
  congr 1
  funext j
  have e : r.start.load i ∅ j = (r.slip i j).root := Finset.union_empty _
  simp only [cost]
  rw [e]
  rfl

theorem square (i : I) (C : Tokens)
    (hx : r.start.Stowed i C) (hy : a.Stowed i C)
    (e : ∀ j, deg (r.start.cargo i j) + deg (r.slip i j).rest = deg (a.cargo i j)) :
    r.spar.Square i C := by
  apply Spar.square_of_script hx hy
  intro j k
  by_cases h : j = k
  · subst k
    right
    refine ⟨deg (r.slip i j).rest, Payload.carry (M.bench i).A (r.slip i j).fee _, ?_⟩
    intro Z d
    have g : deg (r.start.load i Z j) + deg (r.slip i j).rest = deg (a.load i Z j) := by
      erw [hx.degree d,hy.degree d,add_right_comm,e]
    refine ⟨g, (((r.start.box i Z).diagonal_broadcast (a.box i Z)
      (r.cost i Z)).eq j).trans ?_⟩
    simp only [cost,put,M.book_join i _ _ _ g]
    exact (Payload.act_carry ..).symm
  · left
    intro Z _
    exact ((r.start.box i Z).diagonal_broadcast _ _).ne h

end Running

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
