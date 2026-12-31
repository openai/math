module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Tray
public import OAI.NumberTheory.Langlands.AG.Semantics

/-!
# Tapping the tray palette via the path in one slot
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {a : ℕ} {q : Eon}

namespace Eon.Valid

variable (h : q.Valid S a) (i : R.I)

/-- Height of a slot (includes the jet level at which it acts). -/
def height (h : q.Valid S a) (i : R.I) : SlotLevel (S.profile i).word :=
  ⟨a,q.t,q.m,q.m + S.buffer,h.safe i,S.room ..⟩

lemma ribbon_equivariant :
    (h.ppAct i).Equivariant ((h.height i).ribbon R.p R.k R.σ) (h.pathMap i)
      (pb.fst ..) :=
  GD.Action.equivariant_pull _ _

variable [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]

variable (α : Type)

def pipe :
    (h.reed i α).Y ⟶ palette ((h.height i).spine R.p R.k R.σ) α :=
  palette.bank ((h.height i).colorable R.p R.k R.σ)
    (pb.isPullback _ (h.path i)) α

lemma pb_pipe : IsPullback (h.pipe i α) (palette.proj _ _)
    (palette.proj _ _) (h.path i) :=
  palette.pb_bank ..

lemma pipe_equivariant :
    (palette.action (h.ppAct i) α).Equivariant ((h.height i).tray R.p R.k R.σ α)
      (h.pathMap i) (h.pipe i α) :=
  palette.bank_equivariant _ _ (h.ribbon_equivariant i) _

def tap : (h.reed i α).act.gd.Map ((h.height i).tray R.p R.k R.σ α).gd (h.pipe i α) :=
  (Reed.repeatMap _).trans (h.pipe_equivariant i α).map

lemma tap_arr :
    (h.tap i α).arr ≫ ((h.height i).tray R.p R.k R.σ α).map.arr =
    (h.reed i α).e.map.arr ≫ (h.pathMap i).arr :=
  hom_ext fun _ _ => congrArg (h.pathMap i).arr.app
    (Reframe.Arrow.ext rfl (Shape.Actor.lower_refl _).symm)

lemma tap_cap : ptMap (h.pipe i α) ⁻¹' ((h.height i).cape R.p R.k R.σ α)
    = h.band i α :=
  palette.cap_bank ..

lemma tap_picked {A : R.Alg} (x : (h.reed i α).Y A) z d :
    palette.Picked ((h.pipe i α).app x) z d ↔
      ∃ w, palette.Picked x w d ∧ (pb.fst ..).app w = z :=
  palette.picked_bank ..

end Eon.Valid

variable [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
variable [ReelBase R] [ReelLegend R] [Orientation R.k]
  [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]

variable (R) in
/-- Connection of the actual legend (before auxiliary powers) with the
one on the universal tray. -/
class ReelTap : Prop where
  tap_petal {S : Shape R} {a : ℕ} {q : Eon}
      (h : q.Valid S a) (i : R.I) (x : S.Scroll i a) :
    EO.pull (h.tap i Unit) (h.tap_cap i Unit)
      ((h.height i).petal R.p R.k R.σ x) = h.legend i 0 x

alias Eon.Valid.tap_petal := ReelTap.tap_petal

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
