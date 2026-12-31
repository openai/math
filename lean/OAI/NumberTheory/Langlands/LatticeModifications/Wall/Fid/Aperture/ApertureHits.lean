module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Aperture
public import OAI.NumberTheory.Langlands.AG.ApertureTest
import OAI.NumberTheory.Langlands.MeadowOpen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {S : Shape R} {l : ℕ} [NeZero l]
  [AngleLaw R] [FlatBasic R.k] [CycleAPI R.k] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  {X : Space R.k} [Good X] {f : X ⟶ S.atlas l} {b : Badge S (baseAlg R.k)}
  {c : ECy X (S.overhead l)} {x : pt R.k ⟶ X}

public lemma Aperture.hits (a : Aperture f b x) (hf : Mono f)
    (hc : edition S f b c) : a.Hits c := by
  have := a.good
  have m := (AngleLaw.meadow (R:=R)).meadow (S.Wing l)
  have := m.rep (.id_horiz _)
  have := (AngleLaw.loft S l).rep (.id_horiz _)
  obtain ⟨_,g,hg,hi,α,e,d⟩ := hc
  have eq : a.i ≫ g = a.g :=
    (cancel_mono f).mp (hom_ext fun A v => (hg A _).trans (a.edit A v).symm)
  let δ := α.thenOp (flatOp a.i)
  have io : IsolatedAt a.i a.o := ⟨_,isOpen_univ,trivial,fun _ _ k => a.chart.pt.injective k⟩
  have dt : δ.localDegree a.o = 1 := by
    rw [LocalDegreeAPI.degree_comp _ _ io (a.origin.symm ▸ hi),a.origin,d,
      LocalDegreeAPI.degree_open a.chart,mul_one]
  intro β
  suffices v : (R.chartOp _ (a.i ≫ S.loftIncl l)).eval (ptClass _) =
      δ.eval (ECy.eval (𝟙 X) c) by
    rw [v]
    have aux (h : a.L ⟶ X) (r : a.i ≫ g = h) (s : IsPullback (𝟙 _) a.o x h) :
        β.eval (ECy.eval (𝟙 X) c) = β.act s (δ.eval (ECy.eval (𝟙 X) c)) := by
      cases r
      exact aperture_test s dt _ _
    exact aux _ eq a.fiber
  have u := (S.loft_open (l:=l)).2.bsmooth.flat
  have w := a.chart.bsmooth.flat
  unfold δ
  rw [Op.thenOp, Op.thenAs_eval _ _ _ (.of_good _),e,loftOp,Ground.chartOp, Ground.chartOp,
    ← flatOp_thenAs u w rfl]
  repeat rw [Op.thenAs_eval _ _ _ (.of_good _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
