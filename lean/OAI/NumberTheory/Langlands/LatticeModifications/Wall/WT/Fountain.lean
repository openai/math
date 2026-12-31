module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.WTReady.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.LitCity.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.TwinAPI
public import OAI.NumberTheory.Langlands.AG.API

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Space Mint Lamp Ordnance Lab

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ]
  {E : A.Edition σ} {H : A.Heat}
  {a : ℕ} {q : Eon} {i : R.I} {j : ℕ}
  [LandAPI S] [ChartedAPI R.k]

lemma heat_chart (hv : H.Valid) : Charted H.M.special.space :=
  hv.polarized.charted.pb (LandAPI.habit hv.polarized.layer).chart_sp
    hv.polarized.layer.charted _ _

variable [ReelBase R] [Subsingleton R.I] [OverAPI R]
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelWarm R] [R.Valid]
  (b : A.WTReady) (v : E.Valid) (hv : H.Valid) (s : E.Sends H)
  (D : Drape H.M)
  {h : q.Valid S a} {k : 1 ≤ q.l}
  (le : A.floor ≤ q.l) (mi : H.min ≤ q.l) (bl : S.Bright q.l)

include b v hv s D le mi bl


lemma twins [TwinAPI.{1} R] {x y}
    (e : Node.Faces (D.seam h i k Unit) j x y) :
    (overPost E H h i k Unit).Tunes E.chart j x y .wall := by
  obtain ⟨w,valid⟩ := OverAPI.city b.body v hv s i a k le mi bl Unit
  have T (z : Years S a q.l) {u v}
      (e : Node.Faces (D.seam z.2.1 i (k.trans z.2.2) Unit) j u v) :
      (overPost E H z.2.1 i (k.trans z.2.2) Unit).Tunes E.chart j u v .wall := by
    refine valid.tunes (a := z) b.portrait .wall ?_
    intro i0 x y vx vy
    exact City.twin (overCity E H i a k Unit) (ReelWarm.rim D (heat_chart hv) i a bl k Unit)
      (OverAPI.backed E H D i a k Unit) vx vy e
  exact T ⟨q,h,le_rfl⟩ e

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
