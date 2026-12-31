module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborAPI
public import OAI.NumberTheory.Langlands.AG.Garden
public import OAI.NumberTheory.Langlands.AG.RealCoeff.RealCoeffRat
import OAI.NumberTheory.Langlands.AG.GD.Coin.CoinDet
import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# Rooting via a garden

It suffices to give simultaneous patches for all vertex and auxiliary
prices, plus shades for the prices modified by quotient determinant.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {R : Roster} {S : Shape R}

structure Stem (S : Shape R) where
  n : ℕ
  E : Type
  [fin : Fintype E]
  lead : S.Lead n E
  tag : ℚ ⊗[ℤ] EPic (S.gd 1)

attribute [instance] Stem.fin

def vertex (v : S.Vertex) : Stem S where
  n := R.n
  E := R.E
  lead := S.vertexLead v.1 v.2
  tag := S.vertexPrice v.1 v.2

def extra (j : S.Aux) : Stem S where
  n := (S.profile j.1).dim j.2 + 1
  E := Unit
  lead := S.dstLead j.1 (.inr j.2)
  tag := S.auxPrice j.1 j.2

abbrev Knots (S : Shape R) := S.Vertex ⊕ S.Aux

def knot : Knots S → Stem S := Sum.elim vertex extra

lemma vanish (k : Knots S) (e : (knot k).E) :
    EPicR.cls ((knot k).lead.coin e).line = 0 := by
  cases k with
  | inl v => exact S.vertexCoin_clsR_zero ..
  | inr j =>
    change RealCoeff.of (S.pane j.1 (.inr j.2) e).dst.line.cls = 0
    rw [GD.Pane.cls_dst_eq_src]
    exact S.pane_src_clsR_zero ..

variable {l : ℕ} (hl : 1 ≤ (l:ℕ∞))

namespace Stem

def price (s : Stem S) : EPicR (S.gd l) :=
  EPicR.pull (S.forgetMap hl) (RealCoeff.ratIn s.tag)

lemma rational (s : Stem S) : RealCoeff.Rational (s.price hl) :=
  (RealCoeff.rational_ratIn _).map _

lemma vertex_price (v : S.Vertex) :
    (vertex v).price hl = EPicR.pull (S.forgetMap hl) (S.vertexClass v.1 v.2) := by
  rw [S.vertexClass_eq v.1 RealCoeff.ratIn (fun _ => by rw [RealCoeff.ratIn_tmul,one_smul])]
  rfl

lemma extra_price (j : S.Aux) :
    (extra j).price hl = EPicR.pull (S.forgetMap hl) (S.auxClass j.1 j.2) := by
  simp only [price,extra,auxPrice,panelPrice,RealCoeff.ratIn_tmul,one_smul]
  rfl

/-- Ability to pay quotient determinant on any principal test. -/
def Pays (s : Stem S) : Prop :=
  ∀ {Y : Space R.k} {H : GD Y} [PerfectLocal R.p Y] [PerfectLocal R.p H.arr]
    {y}, H.PrincipalPoint y → ∀ {f} (F : H.Map (S.gd l) f)
    (e : s.E) {n : ℕ} {Q : EQC H} (hQ : Q.val.HasRank n)
    (q : (EQC.pull (F.trans (S.forgetMap hl))).obj (s.lead.coin e).eqc ⟶ Q),
    QC.Surjective q.hom →
    ∃ U, y ∈ U ∧ EPicR.Shade (EPicR.pull F (s.price hl) + EPicR.cls (Q.det hQ)) U

end Stem

structure Flush (S : Shape R) (hl : 1 ≤ (l : ℕ∞)) : Prop where
  base : (S.gd l).TileBase
  garden : (S.gd l).Garden (fun k : Knots S => (knot k).price hl)
  pays (k : Knots S) : (knot k).Pays hl

namespace Flush
variable {hl} [GD.TileAPI R.k]
open Stem

lemma budget (h : Flush S hl) (k : Knots S) (e : (knot k).E) :
    ((EQC.pull (S.forgetMap hl)).obj ((knot k).lead.coin e).eqc).Budget R.p
      ((knot k).price hl) where
  rank := ⟨_, (((knot k).lead.coin e).hasRank).pull _⟩
  det hM := by
    let c := (knot k).lead.coin e
    rw [EPicR.cls, EQC.det_cls_unique hM (c.hasRank.pull _)]
    change EPicR.cls ((c.eqc.det c.hasRank).pull _) = 0
    rw [← EPicR.pull_cls, EPicR.cls, c.det_cls]
    exact (congrArg _ (vanish k e)).trans (map_zero _)
  rational := h.garden.rational k
  weak := h.garden.weak h.base k
  quot hx _ F _ _ hQ q hq := h.pays k hx F e hQ q hq

lemma vertexWeak (h : Flush S hl) (i v) :
    EPicR.pull (S.forgetMap hl) (S.vertexClass i v) ∈ (S.gd l).weak := by
  rw [← vertex_price hl (S := S) ⟨i,v⟩]
  exact h.garden.weak h.base (.inl ⟨i,v⟩)

theorem rooted (h : Flush S hl) : S.Rooted l where
  tiled := h.garden.tile.tiled
  vertexWeak _ := h.vertexWeak
  vertex _ i v e := by
    rw [← vertex_price hl (S := S) ⟨i,v⟩]
    exact h.budget (.inl ⟨i,v⟩) e
  aux _ i j e := by
    rw [← extra_price hl (S := S) ⟨i,j⟩]
    exact h.budget (.inr ⟨i,j⟩) e
  slot _ i w hw := by
    obtain ⟨c,hc,eq⟩ := S.slotPrice_weight i hw
    rw [eq]
    simp only [map_add,map_sum,map_smul]
    let W := (S.gd l).weak
    apply W.add_mem
    · exact sum_mem fun v _ => W.smul_mem (hc v).le (h.vertexWeak i v)
    · refine sum_mem fun j _ => W.smul_mem (hw.pos _).le ?_
      rw [← extra_price hl (S := S) ⟨i,j⟩]
      exact h.garden.weak h.base (.inr ⟨i,j⟩)
  positive _ w hw := by
    obtain ⟨c,hc,eq⟩ := S.widthPrice_weight hw
    let a (j : S.Aux) := w ⟨j.1,.inr j.2⟩
    have ha : ∀ k, 0 < Sum.elim c a k
      | .inl v => hc v
      | .inr j => (hw j.1).pos (.inr j.2)
    rw [eq]
    simp only [map_add,map_sum,map_smul]
    simpa only [Fintype.sum_sum_type,knot,Sum.elim_inl,Sum.elim_inr,vertex_price,extra_price]
      using h.garden.positive h.base ha

end Flush
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
