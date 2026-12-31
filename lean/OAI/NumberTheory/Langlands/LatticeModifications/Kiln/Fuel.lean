module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Gold
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Same

/-!
# The two racks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open CategoryTheory.Langlands
open Dust
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

open Mirror

variable {α : Type} [DecidableEq α] (m : Mill N α)

variable {S : Finset (Finset α)}

abbrev duet (m : Mill N α) (S : Finset (Finset α)) :=
  m.duos S (fun j : S => j.val)

/-- Run an emit arrow in an arbitrary mixer. -/
def stick (A B : Finset α) (j : S) (k : Bool) :
    BTrace (fun x : S => m.double x) (m.b.v A) (m.b.v B) :=
  .step j (m.b.v A ◁ₐ m.proj j k ≫ₐ m.b.mul A j B)

omit [DecidableEq α] in
lemma stick_duet (A B) (j : S) (k : Bool) :
    (stick m A B j k).eval (duet m S) = m.emit A B S j k := by
  rw [stick, BTrace.eval, Palet.plug_proj]; rfl

/-- Ice rack with dummy side variables. -/
def iceFork (c : Cell α) :
    Fork c.G (fun j : c.G => m.double j) (m.b.v c.A)
      (fun _ => m.b.v c.A) (fun i => m.b.v (c.A ∪ i.j)) where
  lo i := stick m _ _ ⟨i.j, i.mates.mem⟩ false
  hi i := stick m _ _ ⟨i.j, i.mates.mem⟩ true
  side _ := .zero

def other (y : S) (i : Pair (S.erase y.val)) : S :=
  ⟨i.j, Finset.mem_of_mem_erase i.mates.mem⟩

lemma other_ne (y : S) (i) : other y i ≠ y :=
  fun h => (Finset.mem_erase.mp i.mates.mem).1 (congrArg Subtype.val h)

/-- Coal rack with side arrows. -/
def coalFork (c : Cell α) (y : c.G) :
    Fork (c.G.erase y.val) (fun j : c.G => m.double j) (m.b.v (c.A ∪ y.val))
      (fun i => m.b.v (c.A ∪ i.j)) (fun i => m.b.v (c.A ∪ y.val ∪ i.j)) where
  lo i := stick m _ _ (other y i) false
  hi i := stick m _ _ (other y i) true
  side _ := stick m _ _ y false

private lemma fits (j j' : S) (A B k) :
    (stick m A B j k).Fits j' false (decide (j = j')) := by
  rw [stick, BTrace.Fits]
  by_cases h : j = j' <;> simp [h]

lemma valid_iceFork (c) : (iceFork m c).Valid := by
  intro j
  refine ⟨false, fun _ => false,
    fun i => decide ((⟨i.j, i.mates.mem⟩ : c.G) = j), fun i =>
    ⟨fits .., fits .., ?_⟩⟩
  change (BTrace.zero).Fits (Y := _) j _ _
  rw [BTrace.Fits]; trivial

lemma valid_coalFork (c y) : (coalFork m c y).Valid := by
  intro j
  by_cases h : y = j
  · subst j
    refine ⟨true, fun _ => false, fun _ => true, fun i => ?_⟩
    simp only [coalFork, stick, BTrace.Fits]
    simp [other_ne]
  · let z := fun i => decide (other y i = j)
    refine ⟨false,z,z, fun i => ⟨fits .., fits .., ?_⟩⟩
    simp [coalFork, stick, BTrace.Fits, h]

open Rack

/-- Dust columns with a top-coordinate constraint. -/
def clog {C' : Ac.{0}} [Abel C'] [Measured C']
    (P : Palet N C') (c : Cell α) (L : P.Cut (m.term c.A c.G)) :=
  P.comap (bipro.proj (m.cell c).X (Bits.top _)) L

lemma iceFork_le (c : Cell α) (H : G.c.Cut (m.b.v c.A)) (h : ℝ) :
    ((iceFork m c).rack (duet m c.G)).price G H h ≤
      G.c.cost (clog m G.c c (G.c.wr H (m.car c.G))) (m.cell c).d (G.floor h _) := by
  let V := fun _ : Pair c.G => m.b.v c.A
  let f : Mor (col (m.car c.G) (m.b.v c.A) V) (m.cell c).col := bipro.lift p
  have fp (i) : f ≫ₐ bipro.proj (m.cell c).X i = p i :=
    bipro.lift_proj ..
  have eq : ((iceFork m c).rack (duet m c.G)).d = f ≫ₐ (m.cell c).d := by
    apply bipro.ext_in; intro i
    erw [d_proj, Mor.seq_assoc, Problem.d_proj, row, Mor.seq_sub,
      ← Mor.seq_assoc f, fp, ← Mor.seq_assoc f, fp]
    simp only [Fork.rack, iceFork, stick_duet, BTrace.eval, Mor.seq_zero, add_zero]
    rfl
  erw [price, eq, G.c.cost_seq]
  apply G.c.cost_mono _ _ le_rfl
  erw [clog, ← G.c.map_le, ← G.c.map_seq, fp]
  have k := (G.pool_piled (m.car c.G) (pinch V H)).proj (.inl (Bits.top c.G))
  erw [pinch, ite_eq_left rfl] at k; exact k

lemma coalFork_le (c : Cell α) (y : c.G) :
    ((coalFork m c y).rack (duet m c.G)).price G ⊤ G.W ≤
      G.c.cost ⊤ (m.stack c.A c.G (c.G.erase y.val) y.val) ⊥ := by
  let J := c.G.erase y.val
  let V := fun i : Pair J => m.b.v (c.A ∪ i.j)
  let D := col (m.car c.G) (m.b.v (c.A ∪ y.val)) V
  let P := m.problem (c.A ∪ y.val) c.G J
  let Q := m.problem c.A c.G J
  let f : Mor D P.col := bipro.lift p
  let g : Mor D Q.row := bipro.lift q
  have fp (i) : f ≫ₐ bipro.proj P.X i = p i := bipro.lift_proj ..
  have gq (i) : g ≫ₐ bipro.proj Q.Y i = q i := bipro.lift_proj ..
  have eq : ((coalFork m c y).rack (duet m c.G)).d =
      bip.lift f g ≫ₐ m.stack c.A c.G J y.val := by
    apply bipro.ext_in; intro i
    erw [d_proj, row, Mill.stack, bip.lift_desc, Mor.add_seq, Mor.seq_assoc,
      Problem.d_proj, Mor.seq_sub, ← Mor.seq_assoc f, fp, ← Mor.seq_assoc f, fp,
      Mor.seq_assoc g, bipro.map_proj, ← Mor.seq_assoc g, gq]
    simp only [Fork.rack, coalFork, stick_duet]
    rfl
  erw [price, G.floor_full, eq, G.c.cost_seq]
  exact G.c.cost_mono _ le_top le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
