module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Wheel.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Dryer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.LoftDim
public import OAI.NumberTheory.Langlands.AG.ChowBuild
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.ApertureTest
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.MeadowOpen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {S : Shape R} {l : ℕ} [NeZero l]
  {X U : Space R.k} {f : X ⟶ S.atlas l}
  {P : Reframe.Raw S l X} {u : U ⟶ X} {y : U (baseAlg R.k)}
  {b : Badge S (baseAlg R.k)}


omit [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k] in
private lemma trace (w : Wheel f b (u.app y)) (hw : w.Recovers P)
    (t : Chamber P u y) : t.i ≫ w.g = t.g ≫ u :=
  hom_ext fun A _ => (hw A _).trans (t.edit _ _).symm


variable [ChartDimAPI R.k] [ECyAPI R.k] [EtaleModelAPI R.k] [QPFlatAPI R.k]
  [ChartPullFlat R.k] [AngleLaw R] [LocalDegreeAPI R.k] [FlatCyclesAPI R.k]
  [ChowPointAPI R.k] [CarrierAPI R.k]
  [Ground.Basis R.toGround] [Brooke.Sound R] [MeadowQP R.toGround]


omit [EtaleModelAPI R.k] [QPFlatAPI R.k] [ChartPullFlat R.k] [LocalDegreeAPI R.k]
  [ChowPointAPI R.k] [CarrierAPI R.k] in
lemma tracks [Good U] (hx : Charted X) (xd : DimLE X (S.overhead l)) (hu : PQPChart u)
    (w : Wheel f b (u.app y)) (hw : w.Recovers P)
    (t : Chamber P u y)
    (c : ECy X (S.overhead l)) {ξ : Op (spot y)}
    (hc : ξ.eval (ECy.eval u c) = ptClass _) :
    ∃ α : Op t.g, α.eval (ECy.eval u c) =
      etPull t.i ((S.loftOp l).eval (ptClass _)) := by
  obtain ⟨hl,hd⟩ := loft_small R S l
  have := hl.good
  rw [← hc]
  apply dryer (PerfectQP.pt ..) hx hl w.pb (S.loftOrigin l) w.zero xd
    (Brooke.Sound.rect_dim (prod.isPullback ..) hx hl.charted xd hd)
    (by rw [sub_add_eq_sub_sub, sub_self, zero_sub]; exact AngleLaw.loft S l) fullLoft c hu ξ t.chart
  rw [spot_comp, ← w.trace]
  exact trace w hw t

public lemma Wheel.hits_one [Good U] (hx : Charted X) (xd : DimLE X (S.overhead l)) (hu : PQPChart u)
    (w : Wheel f b (u.app y)) (hw : w.Recovers P) (t : Chamber P u y)
    (c : ECy X (S.overhead l))
    (hi : IsolatedAt ((u ≫ f) ≫ wing (f.app (u.app y))) (spot y))
    (hc : localDegree ((u ≫ f) ≫ wing (f.app (u.app y))) (spot y) (ECy.eval u c)
      ((R.meadowOp _).eval (ptClass _)) = 1) :
    t.Reads c 1 ∧ ∃ ξ : Op (spot y), ξ.eval (ECy.eval u c) = ptClass _ := by
  have m := R.meadow_strong (S.Wing l)
  have := m.rep (.id_horiz _)
  have du := (pt_duality _).strong m
  have := hu.domain.qcSepScheme
  have hy : ClosedImm (spot y) :=
    .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated
  obtain ⟨ξ,hξ⟩ := edict_extract hy du (ne_zero_of_eq_one hc)
  refine ⟨?_,ξ,hξ⟩
  obtain ⟨α,ha⟩ := tracks hx xd hu w hw t c hξ
  let f' := (u ≫ f) ≫ wing (f.app (u.app y))
  have e : t.g ≫ f' = t.i ≫ spanWing l w.y := by
    dsimp [f']
    rw [← w.circle,Category.assoc u, ← Category.assoc t.g, ← Fid.trace w hw t,Category.assoc]

  have := t.good
  have hl := (loft_small R S l).1
  have := hl.good
  have iti := (t.chart.domain.bsmooth hl t.chart.etale).flat
  have ti := Shape.loft_open (S := S) (l := l) |>.2 |>.bsmooth |>.flat
  have sp : IsolatedAt (spanWing l w.y) (t.o ≫ t.i) :=
    t.origin.symm ▸ AngleLaw.isolation.span ..
  have o : t.o ≫ t.g = spot y := t.fiber.w.symm.trans (Category.id_comp _)
  have is : IsolatedAt t.g t.o :=
    IsolatedAt.of_comp (g:=f') (by rw [e]; exact (isolatedAt_etale t.chart.etale _).comp sp)
  have da : α.localDegree t.o = 1 := by
    obtain ⟨β,hβ⟩ := du.surj f' (ECy.eval u c)
    rw [← hβ, localDegree_eval du] at hc
    have one : β.localDegree (t.o ≫ t.g) = 1 := by rwa [o]
    rw [← mul_one (α.localDegree _), ← one, ← LocalDegreeAPI.degree_comp α β is (o.symm ▸ hi),
      ← localDegree_eval du, Op.thenOp, Op.thenAs_eval _ _ _ (.of_good _), hβ, ha]
    rw [one, e,etPull_flat, localDegree_etale t.chart.etale iti sp _ du,t.origin]
    exact AngleLaw.wing_degree ..

  constructor
  · exact iti.comp ti
  intro β
  rw [one_smul, aperture_test t.fiber da (ECy.eval u c) β, ha,etPull_flat]
  rw [loftOp,Ground.chartOp, Ground.chartOp, ← flatOp_thenAs ti iti rfl]
  repeat rw [Op.thenAs_eval _ _ _ (.of_good _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
