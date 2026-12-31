module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reeving
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TrimRig
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Links between skiffs

Maps between skiff chests compatible with passive steps. This naturality
can be checked by year-local uniformity of entries in the two chests:
each entry lifts uniformly in the state from a single payload.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

structure Spar (a b : RigSkiff M) where
  arr (i Z) : (M.bench i).Arr (a.hold i Z) (b.hold i Z)

namespace RigSkiff

variable (a : RigSkiff M)

def Stowed (i) (C : Tokens) :=
  ∀ j, a.cargo i j ⊆ C

variable {a} {i} {C Z Y : Tokens}

theorem Stowed.degree (h : a.Stowed i C) (d : Disjoint C Z) (j) :
    deg (a.load i Z j) = deg (a.cargo i j) + deg Z :=
  deg_union (d.mono_left (h j))

theorem Stowed.extend (h : a.Stowed i C) (d : Disjoint (C ∪ Z) Y) (j) :
    deg (a.load i Z j) + deg Y = deg (a.load i (Z ∪ Y) j) := by
  rw [load,load,← Finset.union_assoc,deg_union
    (d.mono_left (Finset.union_subset_union (h j) (Finset.Subset.refl Z)))]

end RigSkiff

theorem Machine.book_join (M : Machine I) (i : I) (X Y Z : Tokens)
    (h : deg X + deg Y = deg Z) :
    (M.book i).mul X Y Z = (M.R i).mul h := by
  unfold book Graded.book
  dsimp
  rw [dite_eq_left h]

theorem StepOp.act_grade {Y : I → Tokens} {E : Battery M}
    (f : StepOp Y E) (i) (X Z : Tokens) (h : deg X + deg (Y i) = deg Z) :
    (M.bench i).F.map (f.act i X Z) =
      Payload.act (M.bench i).A ((M.bench i).F.map (f.val i)) ((M.R i).mul h) := by
  erw [act,M.book_join i _ _ _ h,Payload.act,Active.wl_passive,← AF.map_seq]
  rfl

namespace Spar

variable {a b c : RigSkiff M} (f : Spar a b)

def watch (p : Lamps M) (i Z) := (p i).eye.map (f.arr i Z)

def entry (i Z) := (a.box i Z).grid.cell (b.box i Z).grid (f.arr i Z)

def Square (i : I) (C : Tokens) :=
  ∀ (Z) (_ : Disjoint C Z) {Y : I → Tokens} (_ : Disjoint (C ∪ Z) (Y i))
    {E : Battery M} (g : StepOp Y E),
  (M.bench i).A.wr (f.arr i Z) (E i) ≫ₐ (M.bench i).F.map (b.hoist i g Z (Z ∪ Y i)) =
    (M.bench i).F.map (a.hoist i g Z (Z ∪ Y i)) ≫ₐ
      (M.bench i).A.wr (f.arr i (Z ∪ Y i)) (E i)

def Natural (s : Station I) (C : I → Tokens) :=
  ∀ᶠ i in s.U.f, f.Square i (C i)

def comp (g : Spar b c) : Spar a c :=
  ⟨fun i Z => f.arr i Z ≫ₐ g.arr i Z⟩

theorem watch_comp (g : Spar b c) (p : Lamps M) (i Z) :
    (f.comp g).watch p i Z = f.watch p i Z ≫ₐ g.watch p i Z :=
  (p i).eye.map_seq ..

variable {f} {s : Station I} {C : I → Tokens}

theorem Natural.comp {g : Spar b c} (hf : f.Natural s C) (hg : g.Natural s C) :
    (f.comp g).Natural s C := by
  filter_upwards [hf,hg] with i h k
  intro Z d Y d' E op
  simp only [Spar.comp, Active.wr_seq]
  rw [Mor.seq_assoc,k Z d d' op,← Mor.seq_assoc,h Z d d' op,Mor.seq_assoc]

variable {i : I} {C₀ : Tokens}

theorem Square.watch (h : f.Square i C₀) (p : Lamps M) (Z) (d : Disjoint C₀ Z)
    {Y : I → Tokens} (d' : Disjoint (C₀ ∪ Z) (Y i)) {E} (g : StepOp Y E) :
    a.hoisted i p g Z (Z ∪ Y i) ≫ₐ
      (p i).eye.map ((M.bench i).A.wr (f.arr i (Z ∪ Y i)) (E i)) =
    (p i).eye.map ((M.bench i).A.wr (f.arr i Z) (E i)) ≫ₐ b.hoisted i p g Z (Z ∪ Y i) := by
  change (p i).eye.eval.map _ ≫ₐ _ = _ ≫ₐ (p i).eye.eval.map _
  rw [← (p i).eye.map_passive, ← (p i).eye.map_passive, ← (p i).eye.map_seq,
    ← (p i).eye.map_seq,h Z d d' g]

def Script (f : Spar a b) (i : I) (C : Tokens) (j k) :=
  (∀ Z, Disjoint C Z → f.entry i Z j k = 0) ∨
  ∃ (g : Grade) (x : (M.bench i).Arr (a.ballast i j) ((M.R i).v g ⊗ₒ b.ballast i k)),
    ∀ Z, Disjoint C Z → ∃ h : deg (a.load i Z j) + g = deg (b.load i Z k),
      f.entry i Z j k = Payload.act (M.bench i).A x ((M.R i).mul h)

theorem square_of_script (ha : a.Stowed i C₀) (hb : b.Stowed i C₀)
    (h : ∀ j k, f.Script i C₀ j k) :
    f.Square i C₀ := by
  intro Z d Y d' E op
  have d'' : Disjoint C₀ (Z ∪ Y i) :=
    Finset.disjoint_union_right.mpr ⟨d,d'.mono_left Finset.subset_union_left⟩
  apply Chest.lash_square
  intro j k
  change Payload.reeve _ (f.entry i Z j k) _ ≫ₐ _ =
    _ ≫ₐ Payload.reeve _ (f.entry i (Z ∪ Y i) j k) _
  rcases h j k with z|⟨g,x,w⟩
  · simp only [z _ d,z _ d'',Payload.reeve,Active.wr_zero,Mor.zero_seq,Mor.seq_zero]
  · obtain ⟨e,we⟩ := w _ d
    obtain ⟨r,wr⟩ := w _ d''
    rw [we,wr,op.act_grade i _ _ (ha.extend d' j),op.act_grade i _ _ (hb.extend d' k)]
    exact Payload.reeve_interchange ..

end Spar

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
