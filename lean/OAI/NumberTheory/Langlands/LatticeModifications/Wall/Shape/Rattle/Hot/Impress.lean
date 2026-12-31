module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot.Print
public import OAI.NumberTheory.Langlands.Soot
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
public import OAI.NumberTheory.Langlands.AG.Cancel

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  (z : r.Hot) {l m : ℕ} [NeZero l] {k : S.Fits m l}

lemma Print.unique [SmokeAPI R] [Good (S.atlas l)]
    {y c d} (h : z.Print k y c) (h' : z.Print k y d) : c = d :=
  z.detect k h.degree h'.degree (h.matches_.trans h'.matches_.symm)

variable [Crossing R.p R.k R.n R.E]
  [PairProper R.p R.k R.n R.E] [CrossGap R.p R.k R.n R.E]
  [ChartChow R.k] [ChartChowAPI R.k]
  [CycleAPI R.k] [CarrierAPI R.k] [FlatAPI R.k]
  [ChartedAPI R.k] [EulerOnAPI R.k] [EulerAPI R.k] [ChernAPI R.k]
  [CorrMatrix R.p R.k R.n R.E] [CrossingLaws R.p R.k R.n R.E]

variable {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l' : ℕ}
  {p : r.Roll A M B l l'}
  {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}

lemma print_paint (wave : p.Wave e k k') (w : p.Wake e k k')
    (h : (e z).Vertical M.param) :
    z.Print k (push w.map p.spool.foam) (z.paintOp m) := by
  have v := wave.reflux
  have := v.surface.good
  have := v.model.good
  have pf : BProper r.flow := .pi_map fun _ => pair.fst_proper ..
  have pp := (pair.fst_proper ..).base (z.view_pb k)
  have l : BProper (z.focus k) :=
    BProper.of_comp (by rw [z.focus_base]; exact pf.base (pb.isPullback ..)) pp.rep
  refine ⟨l,(Corr.bare_degree z.a.rx z.a.ry).base _,?_⟩
  intro _
  have c := v.range ▸ v.closed.carries
  have feeds : z.trade.Feeds p.spool.foam
      ((w.map ≫ z.focus k) ≫ z.view k) := by
    rw [Category.assoc,z.focus_view,
      Model.foam, dite_eq_left (inferInstance : Good p.spool.space)]
    refine Scent.feeds z c ?_ (p.submerged h) (w.scent z) _
    rw [eulerAt_top (QC.unit_isLine _) _ c (by rfl)]
    let L : QC.Line p.spool.space := ⟨_, QC.unit_isLine _⟩
    have eq : c1 L + c1 L = c1 L :=
      (c1_mul L L).symm.trans (c1_iso (QC.tensorLid _))
    exact add_left_cancel (eq.trans (add_zero _).symm)

  have eq : (w.map ≫ z.focus k) ≫ pb.snd .. = p.spool.special.base := by
    rw [Category.assoc,z.focus_base]; exact w.base
  have pm := (wave.proper w).bproper_of_target (wave.reeds.size k).1
  have := (wave.reeds.size k).1.good
  have := pp.rep.source
  rw [← push_comp pm l, ← v.push, ← eq, paintOp, Op.base_act]
  exact (feeds _ rfl ((pm.comp l).comp pp)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
