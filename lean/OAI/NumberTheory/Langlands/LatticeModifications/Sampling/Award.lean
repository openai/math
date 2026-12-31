module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes
public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper.Harvest
import OAI.NumberTheory.Langlands.AG.Smooth

/-! Cost certificates at the harvest pieces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory GD Pixel

variable {R : Roster} {S : Shape R} {O : Layer S} {D : Setting R}
         [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k] [NeZero O.level]

/-- Fee certified at a piece by a local degree. -/
def Award (r : Reading D O)
    {Y : Special O}
    {t : Y.gd.Pixel} (z : ECy t.space (S.overhead O.level))
    {p : Y.gd.Pixel} (hp : p ≤ t)
    (a : PlaqueRoot D.plaques) (b : ℚ) : Prop :=
  ∃ (x : RootPt Y (baseAlg R.k))
    (U : Space R.k) (u : U ⟶ p.space) (v : U (baseAlg R.k)),
    IsTicket r a x ∧ PQPChart u ∧ (u ≫ p.inc).app v = x.pt ∧
    localDegree
      (u ≫ p.inc ≫ Y.map ≫ O.spBase ≫ Shape.wing (x.badge.low O.level))
      ((ptIso _).hom ≫ ofPoint v)
      (ECy.eval (u ≫ narrow hp) z)
      ((R.meadowOp _).eval (ptClass _)) = b

variable {r : Reading D O} {wt : PlaqueRoot D.plaques → ℝ}
    {μ : Cup.Degree O.spAct.gd (S.overhead O.level)}
variable [Cup.API R.k] [ChartDimAPI R.k] [ECyAPI R.k]

lemma sum_award (h : RootRate r wt μ)
    {Y : Special O} (hy : Charted Y.space) (ha : Y.gd.Airy)
    {t : Y.gd.Pixel} (st : Cup.Stage O.spAct.gd t.gd (t.inc ≫ Y.map))
    (hd : DimLE t.space (S.overhead O.level)) (z : ECy t.space (S.overhead O.level))
    (rb : t.Ribbon)
    (a : rb.I → PlaqueRoot D.plaques) (b : rb.I → ℚ)
    (k : ∀ i, Award r z (rb.le i) (a i) (b i)) :
    μ.cup.app t.gd (t.inc ≫ Y.map) [] z = ∑ i, wt (a i) * (b i : ℝ) := by
  rw [rb.cup_nil h.valid.laws.toCovariant hy ha hd st]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨x,U,u,v,tic,cu,xv,e⟩ := k i
  have et := (rb.open_base hy i).etale
  have pp := ((stage_narrow hy ha (rb.le i)).comp st).proper
  have pd := ((rb.piece i).space_charted hy).dimLE_etale st.charted et hd
  rw [h.rate Y hy _ pp pd (rb.irred i) _ x (a i) tic u cu v xv, ECy.eval_pull et cu, e]

variable {σ : Type} {Y : Deck O σ} {d : ℕ} {s : Y.special.gd.Pixel}
variable {H : Hasse s d} (hH : H.Proper (S.overhead O.level))

lemma taxes_formula
    (hy : Charted Y.special.space) (ha : Y.special.gd.Airy)
    (st : Cup.Stage O.spAct.gd s.gd (s.inc ≫ Y.special.map)) (hp : H.line ∈ Cup.port _)
    (rb : (H.step d).Ribbon)
    (a : rb.I → PlaqueRoot D.plaques) (b : rb.I → ℚ)
    (k : ∀ i z, Y.Wet s z → Award r (hH.harvest z) (rb.le i) (a i) (b i))
    {I} (t : taxes Y r d s H.line wt I) :
    I = H.q ^ d * ∑ i, wt (a i) * (b i : ℝ) := by
  obtain ⟨μ,n,z,rfl,h,w,rfl⟩ := t
  have e := sum_award h hy ha ((stage_narrow hy ha (H.sub d)).comp st)
    hH.dim_last (hH.harvest z) rb a b (fun i => k i z w)
  exact (hH.harvest_cup z h.valid.laws.toCuts hy ha st hp).trans (congrArg _ e)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
