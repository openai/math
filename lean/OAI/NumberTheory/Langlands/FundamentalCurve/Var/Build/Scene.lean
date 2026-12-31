module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Splice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.IssueCheck


/-!
# Mounted machines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

@[instance_reducible]
def deck : Board T.d m.rows m.amb :=
  (roots T m.A).pair (spool m.pins)

@[instance_reducible]
def base : Frame T m.A.pos m.pins.pos := Frame.bare (pins m.pins)

lemma deck_good : (deck m).Good (base m).plan :=
  Board.Good.pair roots_good (spool_good _)

/-- Full curtain on base rows. -/
def play : Rule T.d m.rows := bar m.pins Sum.inl Sum.inr

lemma play_graph : play m = Rule.graph (base m).P := curtain_graph _

lemma play_wall : play m = wall (base m).p := (base m).wall_eq.symm

def scene (T : System t) : Scene (palette T) :=
  ⟨fun m ↦ (deck m).eval (play m)⟩

lemma rel : (scene T).rel m = (deck m).eval (play m) := rfl

lemma pair_move :
    ((deck m).pair (deck n)).Move (deck (m.pair n)) (m.onPair n) Board.through :=
  Board.Move.through (roots T m.A) (spool m.pins) (roots T n.A) (spool n.pins)

lemma pair_play :
    ((play m).relabel Sum.inl ⊓ (play n).relabel Sum.inr).relabel Board.through =
      play (m.pair n) := by
  simp only [play, Rule.relabel_inf, relabel_bar]
  exact Eq.symm ((bar_pair _ _ _ _).trans
    (congrArg₂ (· ⊓ ·) (bar_shift ..) (bar_shift ..)))

lemma take_move (c : Loom (palette T) m.A) :
    ((deck m).pair (spool c)).Move (deck (m.take c)) (m.onTake c) (Equiv.sumAssoc ..) :=
  Board.Move.assoc (roots T m.A) (spool m.pins) (spool c)

lemma take_play (c : Loom (palette T) m.A) :
    (play (m.take c)).relabel (Equiv.sumAssoc ..).symm =
      (play m).relabel Sum.inl ⊓ bar c (Sum.inl ∘ Sum.inl) Sum.inr := by
  simp only [play, relabel_bar]
  exact bar_pair m.pins c _ _

lemma link (c : Loom (palette T) m.A) :
    (scene T).link m c = ((deck m).pair (spool c)).eval
      ((play m).relabel Sum.inl ⊓ bar c (Sum.inl ∘ Sum.inl) Sum.inr) := by
  rw [← take_play]
  exact (take_move m c).symm.eval _

variable {m n}

lemma iso_move (e : m.Iso n) :
    (deck m).Move (deck n) e.coh (Equiv.sumCongr e.a e.p.equiv) :=
  (Board.coh (fun _ : Unit ↦ (anchor T).board)
    (x := ⟨m.A,fun _ ↦ ()⟩) (y := ⟨n.A,fun _ ↦ ()⟩)
    ⟨e.a,fun _ ↦ rfl⟩).pair
    (Board.coh (fun x ↦ x.stamp.pin.board) e.p)

lemma iso_play (e : m.Iso n) :
    (play m).relabel (Equiv.sumCongr e.a e.p.equiv) = play n := by
  rw [play, relabel_bar, play, bar_iso e.p, bar_shift]
  rfl

lemma empty_play : play (.empty (palette T) A) = ⊤ :=
  top_unique ((le_bar ..).mpr fun j ↦ Empty.elim j)

lemma scene_sound (T : System t) : (scene T).Sound where
  iso e := by rw [rel, rel, (iso_move e).eval, iso_play]
  pair m n := by rw [rel, rel, rel, Board.tensor_eval, (pair_move m n).eval, pair_play]
  empty _ := by rw [rel, empty_play, Board.top]
  le m c := by
    rewrite [link, rel, Board.tensor_left _ (spool c)]
    exact Board.mono _ inf_le_left

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
