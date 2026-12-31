module

import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.AG.Cup.Atom
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-! Sum the raw calibration by components. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space _root_.CategoryTheory MeasureTheory Set

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [ChartDimAPI R.k] [MeadowQP R.toGround] {S : Shape R} [S.BedAPI] [S.WhirAPI] [S.WeightLaw]
  {l : ℕ} [NeZero l] {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)}

private lemma irred {X : Space R.k} {f : X ⟶ S.atlas l}
    (hx : Cup.Thin (S.gd l) (S.overhead l) f) (hi : IrreducibleSpace X.Pt)
    (h : Orchard.Cover b f) (z : ECy X (S.overhead l)) :
    (S.rawDegree l).mass f z =
      ∑ i, (S.gather f f z ((b i).low l) : ℝ) / R.Haar.real (b i).stabilizer := by
  have st := Stand.raw hx
  have e := st.eye hi
  rw [hx.closed.pt.isClosed_range.closure_eq] at e
  obtain ⟨_,hy⟩ := e.irred.nonempty
  obtain ⟨i,a⟩ := mem_iUnion.mp (h.sub hy)
  have bd := S.bed l
  have r := bd.hit_eq e (h.gaze i) ⟨_,hy,a⟩
  obtain ⟨x,hx'⟩ := hx.charted.exists_ratPt_lift bd.charted (r.symm ▸ (b i).low_mem_canopy l)
  have qp := (PQPProper.of_closedImm hx.charted bd.charted hx.closed).rep.domain flightPQP
  have q : S.wingNumber f z x = S.wingMoment f x z := by
    have t := (S.whirLaw l).chart st.whir qp.chart z x
    rw [Category.id_comp] at t
    exact t
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [(S.weight l).formula hx hi x _ hx'.symm, ← hx',
        gather_mono (ChartDimAPI.mono (ChartDimAPI.closed_immersion hx.closed)),q]
  · intro j _ ne
    rw [gather_miss, Rat.cast_zero, zero_div]
    rintro ⟨x,hx⟩
    exact disjoint_left.mp (h.apart ne) ((b j).low_mem_canopy l)
      (r ▸ ⟨_,by rw [← hx]; exact ptMap_ratPt ..⟩)

public lemma canvas [ECyAPI R.k] : Canvas S where
  toWeightLaw := inferInstance
  toWhirAPI := inferInstance
  pqp _ _ := flightPQP
  mass {l} _ {X} {f} hx {ι} _ {b} h z := by
    have bw := S.bed l
    have hc := Cup.cart_restrict hx.charted bw.fresh.toAiry hx.closed hx.stable
    have w := (Stand.raw hx).whir
    induction z using Cup.Atom.whole_induction hx.charted hx.dim (hc.fresh bw.fresh) with
    | zero => simp [← w.collected_apply w.fin]
    | add a b ia ib =>
      rw [map_add,ia,ib]
      simp only [← w.collected_apply w.fin,map_add,Rat.cast_add,add_div,Finset.sum_add_distrib]
    | @whole Y I j hy hd hw hj J hJ z =>
      have t : Cup.Thin _ _ (j ≫ f) :=
        ⟨hy,hd,hj.comp hx.closed,(hJ.trans hc).stable⟩
      rw [(S.weight l).valid.push hx j hj t, irred t hw.irred (h.pre j)]
      simp only [w.gather_push w.fin (PQPProper.of_closedImm hy hx.charted hj)
          (Stand.raw t).whir]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
