module

public import OAI.NumberTheory.Langlands.Low.Door.Basic
public import OAI.NumberTheory.Langlands.Wires.Up
public import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Quiet
import OAI.NumberTheory.Langlands.MapWire
import OAI.NumberTheory.Langlands.AF.AFGraph

/-! # Width operations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
namespace Door

variable {D : Cloud} [D.Central] {F : TFun D.N (FB C)}
  (L : Door D F) {d : ℝ} {X Y : D.N}

def Arrow (hd : 0 < d)
    (p : Mor (win d (F X)) (win d (F Y))) (f : Mor (D.W.eval d X) (D.W.eval d Y)) : Prop :=
  L.Pair hd ((eval F d).graphSb p) ((D.W.eval d).graphSb f)

namespace Arrow

variable {L} {hd : 0 < d} {p q : Mor (win d (F X)) (win d (F Y))}
  {f g : Mor (D.W.eval d X) (D.W.eval d Y)} (h : L.Arrow hd p f)

include h

lemma pair : L.Pair hd ((eval F d).graphSb p) ((D.W.eval d).graphSb f) := h

lemma push {u a} (k : L.Pair hd u a) : L.Pair hd (p.push u) (f.push a) := by
  rw [(eval F d).push_via_graph p, (D.W.eval d).push_via_graph f]
  exact L.push _ (L.inf h.pair (L.pull _ k))

lemma pull {u a} (k : L.Pair hd u a) : L.Pair hd (p.pull u) (f.pull a) := by
  rw [(eval F d).pull_via_graph p, (D.W.eval d).pull_via_graph f]
  exact L.push _ (L.inf h.pair (L.pull _ k))

lemma eq (k : L.Arrow hd q g) : f = g ↔ p = q := by
  rw [← (D.W.eval d).graphSb_inj, h.pair.eq k.pair, AF.graphSb_inj]

end Arrow

lemma wire (hd : 0 < d) (f : Mor X Y) :
    L.Arrow hd ((eval F d).map f) ((D.W.eval d).map f) := by
  simp only [Arrow, AF.graphSb_eq_range, ← AF.map_seq, ← AF.map_add, ← Mor.push_top]
  exact L.push _ (L.top hd X)

lemma scalar (hd : 0 < d) (s : ℝ) (X : D.N) :
    L.Arrow hd (tau s (win d (F X))) (tau s _) := L.tau_graph hd s X

variable {c : ℝ}

lemma up_push {hc : 0 < c} (le : c ≤ d) {u} {a : Sb (D.W.eval c X)} (h : L.Pair hc u a) :
    L.Pair (hc.trans_le le) ((up _ le).push u) ((D.W.up le X).push a) := by
  have hh := (L.scalar _ (d-c) X).push (L.down_pull le h)
  rw [← down_up _ le, ← D.W.down_up le, Mor.seq_push, Mor.seq_push,
    (epic_down _ le).push_pull, (D.W.down_epic le X).push_pull] at hh
  exact hh

lemma up_pull (hc : 0 < c) (le : c ≤ d) {u} {a : Sb (D.W.eval d X)}
    (h : L.Pair (hc.trans_le le) u a) :
    L.Pair hc ((up _ le).pull u) ((D.W.up le X).pull a) := by
  have hh := L.down_push hc le ((L.scalar _ (d-c) X).pull h)
  rw [← down_up _ le, ← D.W.down_up le, Mor.seq_pull, Mor.seq_pull,
    (epic_down _ le).push_pull, (D.W.down_epic le X).push_pull] at hh
  exact hh
variable {L} {hd : 0 < d} {u : Sb (win d (F X))} (h : L.On hd u)
include h

lemma On.up_pull (hc : 0 < c) (le : c ≤ d) : L.On hc ((up _ le).pull u) :=
  (L.up_pull hc le h.pair).on

lemma On.down_push (hc : 0 < c) (le : c ≤ d) : L.On hc ((down _ le).push u) :=
  (L.down_push hc le h.pair).on

lemma On.up_push (le : d ≤ c) : L.On (hd.trans_le le) ((up _ le).push u) :=
  (L.up_push le h.pair).on

lemma On.down_pull (le : d ≤ c) : L.On (hd.trans_le le) ((down _ le).pull u) :=
  (L.down_pull le h.pair).on

lemma On.tau_push (s) : L.On hd ((tau s _).push u) :=
  ((L.scalar hd s X).push h.pair).on

lemma On.tau_pull (s) : L.On hd ((tau s _).pull u) :=
  ((L.scalar hd s X).pull h.pair).on

end Door
end OAI.NumberTheory.Langlands.Low
