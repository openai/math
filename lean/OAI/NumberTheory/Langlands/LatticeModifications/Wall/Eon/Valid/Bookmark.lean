module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Backfill
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed

/-!
# Tapping the tray node
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid

open Set _root_.CategoryTheory AG Space Mint SlotLevel

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  (h : q.Valid S a) (i : R.I)
  {Y : Node R.k}

def tapper : Node.Map (h.node i Unit) ((h.height i).plate R.p R.k R.σ) where
  f := h.pipe i Unit
  map := h.tap i Unit
  sub := (h.tap_cap i Unit).subset

lemma tapper_strict : (h.tapper i).Strict := h.tap_cap i Unit

lemma tapper_arr (g : Y.Map (h.node i Unit)) :
    (g.trans (h.tapper i)).map.arr ≫ ((h.height i).tray R.p R.k R.σ Unit).map.arr =
      (h.grounded i g).arr ≫ (h.pathMap i).arr :=
  congrArg (g.map.arr ≫ ·) (h.tap_arr i Unit)

lemma lift_tapper {u : Y.Map ((h.height i).plate R.p R.k R.σ)}
    {v} {V : GD.Map Y.gd (S.gd q.l) v}
    (e : u.map.arr ≫ ((h.height i).tray R.p R.k R.σ Unit).map.arr =
      V.arr ≫ (h.pathMap i).arr) :
    ∃ w : Y.Map (h.node i Unit), (h.grounded i w).arr = V.arr ∧
      w.trans (h.tapper i) = u :=
  Node.backfill (h.tapper_strict i) (h.reed i Unit).e.actor_cart
    (GD.Action.cart _) (h.pb_pipe ..) (h.tap_arr ..) e

section

variable {A : R.Alg} [PerfectRing A R.p]

abbrev labelPage (x : Badge S A) : (h.height i).page R.p R.k R.σ A :=
  (x.slip q.t q.m).1 i

omit [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E] in
lemma over_labelPage (x : Badge S A) :
    (uBranch.atlas ..).app (h.labelPage i x) =
      (h.path i).app (x.low _) :=
  congrArg (S.slot q.m i).app (x.front_slip (t := q.t) h.fits)

omit [ReelBase R] in
lemma link_sight {T : Shape R} {b : ℕ} {r : Eon} (g : r.Valid T b)
    {p : (h.reed i Unit).Y A} {p' : (g.reed i Unit).Y A}
    {x : Badge S A} {y : Badge T A}
    (hx : x.low _ = (h.reed i Unit).base.app p)
    (j : R.JAll)
    (hs : Sight ((h.pipe i Unit).app p) ((g.pipe i Unit).app p')
      (fun k => h.labelPage i (k • x)) (fun k => g.labelPage i ((j*k) • y))) :
    h.Link g i j some p p' x y := by
  obtain ⟨L,rx,rp⟩ := hs
  refine ⟨fun z w => x.low q.l = z.val.2 ∧ L z.val.1 w.val.1, ?_, ?_⟩
  · intro z k
    constructor
    · intro t
      obtain ⟨d,e,u⟩ := (rx z.val.1 k).mp t.slot.symm
      let w : g.piece i A := ⟨(d,((j*k) • y).low _),
        (congrArg (uBranch.atlas ..).app u).trans (g.over_labelPage ..)⟩
      exact ⟨w,⟨t.low,e⟩,rfl,u.symm⟩
    · rintro ⟨w,⟨low,e⟩,t⟩
      exact ⟨low,((rx _ k).mpr ⟨_,e,t.slot.symm⟩).symm⟩
  · rintro z ⟨⟩
    constructor
    · intro t
      obtain ⟨d,e,u⟩ := (rp z.val.1).mp ((h.tap_picked ..).mpr ⟨z,t,rfl⟩)
      obtain ⟨w,u',rfl⟩ := (g.tap_picked ..).mp u
      exact ⟨w,(),rfl,⟨hx.trans t.over,e⟩,u'⟩
    · rintro ⟨w,⟨⟩,_,⟨low,e⟩,t⟩
      have u := (rp z.val.1).mpr ⟨_,e,(g.tap_picked ..).mpr ⟨w,t,rfl⟩⟩
      obtain ⟨z',u,f⟩ := (h.tap_picked ..).mp u
      rwa [← show z' = z from Subtype.ext
        (Prod.ext f (u.over.symm.trans (hx.symm.trans low)))]

end

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]

lemma tapper_petal (x : S.Scroll i a) :
    (h.tapper i).pull ((h.height i).petal R.p R.k R.σ x) = h.legend i 0 x := by
  rw [(h.tapper_strict i).pull_eq]
  exact h.tap_petal i x

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid
