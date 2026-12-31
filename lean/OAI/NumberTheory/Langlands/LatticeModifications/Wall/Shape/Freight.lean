module

import OAI.NumberTheory.Langlands.AG.Finite

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Opal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CoreCase
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShipMass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VFlare
import OAI.NumberTheory.Langlands.AG.ChowDegree

/-!
Converting the ship's transverse mass to a pension.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [MarkerOrientation R.p R.k R.n R.E]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

variable {S} [S.Hall] [S.Store] [S.PortLaw] [S.CruiseLaw]
    [ChartDimAPI R.k] [ECyAPI R.k] [CycleAPI R.k] [ChowPointAPI R.k]
    [ArenaLaws R] [ShipMassLaw R]

section
variable {w : pt R.k ⟶ S.poles} (r : S.PortRange a t m) (hw : S.WithinCores w a)
include r hw
local notation "π" => pb.snd (S.shore t m w) (S.seat m)

omit [ChowPointAPI R.k] in
lemma freight {z : ECy (S.ship t m w) (R.jetDimens m)}
    (hz : ECy.eval (𝟙 _) z = (S.passOrient t m w).eval (ptClass _)) :
    PQPProper π ∧ S.trimProbe m _ (ECy.push π z) = R.massFactor t := by
  have D := (CruiseLaw.cruise r hw).1
  have T := hall_PQP (S:=S) m
  have p : PQPProper π :=
    pqpp_finite_through D T (𝟙 _) (by
      rw [Category.comp_id]
      exact (S.shore_finite r hw).base (pb.isPullback ..))
  refine ⟨p,?_⟩
  obtain ⟨α,e,top⟩ := ShipMassLaw.ship S r hw
  have := good_arena S
  unfold trimProbe
  simp only [LinearMap.comp_apply,Algebra.linearMap_apply]
  rw [ECy.eval_push p T.chart (.id_horiz _),hz]
  have rb : BRep (toPt (S.trim m)) := (ArenaLaws.leave S m).rep.comp (arena_strong S).rep
  rw [← Op.post_eval (k:=π) (f:=toPt _) (S.passOrient t m w) (p.bproper D.charted T.charted) rb (e:=rfl)]
  erw [←e]
  erw [Op.thenAs_eval _ _ _ (ArenaLaws.leave S m).rep, trimIntegral_leave]
  rw [eq_ratCast]
  congr 1
  apply (ptClass_span (k:=R.k)).1
  rw [LinearMap.toSpanSingleton_apply,LinearMap.toSpanSingleton_apply,chDeg_spec,
    ← Op.post_eval α (proper_arena S) (BRep.id _) (e:=Category.comp_id _),top]
  rw [Op.eval,Op.smul_act,LinearMap.smul_apply, ← Op.eval, Op.unit_eval]

variable [DockOrientLaws R] [S.River]

lemma cargo [NeZero n] (h : S.Fits m n) {U : Space R.k} (cu : PerfectQP U)
    {i : U ⟶ S.atlas n} {P} (pay : pensionTask h i P)
    (d : S.lease t h w ⟶ U) (e : d ≫ i = pb.snd ..)
    {z : ECy _ (S.overhead n)} (hz : ECy.eval (𝟙 _) z = S.stampClass t h w) :
    P (ECy.push d z) = R.massFactor t := by
  obtain ⟨D,dd⟩ := CruiseLaw.cruise r hw
  obtain ⟨L,dl⟩ := S.cruise_lease r hw h
  have := D.good
  have mem : (S.passOrient t m w).eval (ptClass _) ∈ grade _ (R.jetDimens m) := by
    simpa using (S.strong_passOrient r hw).degree.eval ChowPointAPI.duality.degree
  obtain ⟨y,hy⟩ := ECy.exists_eval_id D mem
  obtain ⟨p,c⟩ := freight r hw hy
  have s := (S.board_isPullback t h w).flip
  have b := (River.bridge h).base s
  have hd : PQPProper d := pqpp_finite_through L cu i (by rw [e]; exact (S.shore_finite r hw).pb_snd _)
  rw [← c,← pay D.charted dd p s d e hd]
  congr 2
  apply ECy.eval_id_injective L
  rw [hz,stampClass,targetOrient,
    Op.thenAs_eval _ _ _ (b.rep.brep L.charted D.charted),
    ECy.eval_cap D.charted L.charted b.rep dl (by convert b.degree using 1; omega) D.chart (.id_horiz _), hy]
  rfl

end

variable [DockOrientLaws R] [S.River] [ChartNormalization R.k] [S.Tidy]
    [MeadowQP R.toGround]
variable [NeZero l] {f : X ⟶ S.atlas l} (hx : Cup.Thin (S.gd l) (S.overhead l) f)
variable {w : pt R.k ⟶ S.poles} (hw : S.WithinCores w a)
variable {q : Eon} (v : q.Valid S a) (g : (l : ℕ∞) ≤ q.m)
    {b : Badge S (baseAlg R.k)}

include hx hw

lemma freight_bill {c}
    (t : S.tabletAt f b w v (g.trans v.fits.le) c) :
    S.stampCount q.t v.fits w b * (opal v.fits g).mass f c = R.massFactor q.t := by
  have s := pb.isPullback (S.forget (g.trans v.fits.le)) f
  obtain ⟨d,e,z,hz,eq⟩ := t
  rw [← cargo v.safe hw v.fits ((River.forget _).rep s (thin_pqp hx))
    (gratuity_ok _ g hx s) d e hz,
    eq,map_smul,Rat.smul_def,Rat.cast_natCast]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
