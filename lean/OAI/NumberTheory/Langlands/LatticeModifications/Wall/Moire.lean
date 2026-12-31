module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Freight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Luster
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Visibility
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Keel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin

/-!
Orbit mass by ship wages and visible replacement.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

open MeasureTheory

lemma stabilizer_volume_conj {R : Roster} {S : Shape R} [R.Valid] [S.Tidy]
    (j : R.JAll) (b : Badge S (baseAlg R.k)) :
    R.Haar.real (j • b).stabilizer = R.Haar.real b.stabilizer := by
  have e : ((j • b).stabilizer : Set _) =
      (fun x => j⁻¹ * x) ⁻¹' ((fun y => y * j) ⁻¹' b.stabilizer) := by
    ext x
    change _ ↔ j⁻¹ * x * j ∈ b.stabilizer
    rw [SetLike.mem_coe, Badge.mem_stabilizer, Badge.mem_stabilizer,
      ← Badge.pole_smul, ← Badge.pole_smul, mul_assoc, mul_smul,mul_smul]
    constructor
    · intro h
      rw [Badge.pole_smul _ j⁻¹,h, ← Badge.pole_smul, inv_smul_smul]
    · intro h
      rw [Badge.pole_smul b, ← h, ← Badge.pole_smul, smul_inv_smul]
  rw [Measure.real,e,measure_preimage_mul,measure_preimage_mul_right]
  rfl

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

variable [DockOrientLaws R] [S.River] [ChartNormalization R.k] [S.Tidy]
    [MeadowQP R.toGround]
variable [NeZero l] {f : X ⟶ S.atlas l} (hx : Cup.Thin (S.gd l) (S.overhead l) f)
variable {w : pt R.k ⟶ S.poles} (hw : S.WithinCores w a)
variable {q : Eon} (v : q.Valid S a) (g : (l : ℕ∞) ≤ q.m)
    {b : Badge S (baseAlg R.k)}

variable [R.Valid] [S.Luster] [S.EchoLaw]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
variable [IrreducibleSpace X.Pt] {x : X (baseAlg R.k)} (e : b.low l = f.app x)

include hx e

include hw in
lemma payroll (ew : b.pole = w.app ()) (z) :
    (opal v.fits g).mass f z = (S.wingMoment f x z : ℝ) / R.Haar.real b.stabilizer := by
  obtain ⟨c,t⟩ := Luster.existsAt hx e ew hw v (g.trans v.fits.le)
  have vol : (opal v.fits g).mass f c * R.Haar.real b.stabilizer = 1 := by
    rw [(Badge.ridge_volume v.safe hw v.fits b ew).2, ← mul_assoc, mul_comm _ (Nat.cast _)]
    exact (congrArg (· * _) (freight_bill hx hw v g t)).trans (R.keel _)
  have sp := tablet_spans hx e (c:=c) ⟨inferInstance,w,ew,a,hw,q,v,_,t⟩ z
  conv_lhs => rw [← sp,map_smul,Rat.smul_def]
  rw [div_eq_mul_inv,eq_inv_of_mul_eq_one_left vol]

set_option backward.isDefEq.respectTransparency.types false in
lemma moire [ClosedMarkerAPI R.p R.k R.n R.E] (ha : S.Visible a) (z) :
    (opal v.fits g).mass f z = (S.wingMoment f x z : ℝ) / R.Haar.real b.stabilizer := by
  obtain ⟨c,ec,hp⟩ := S.visible_replace ha (VClosed.field _) b
  let p := (ptIso _).hom ≫ ofPoint hp.lift
  let w := p ≫ S.coreIncl a
  have hw : S.WithinCores w a := fun _ y => S.withinCores_incl a (p.app y)
  have ew : c.pole = w.app () := by simp [w,p,hp.coreIncl_lift]
  obtain ⟨j,r⟩ := Badge.kin_base ec
  rw [← r, stabilizer_volume_conj]
  exact payroll hx hw v g (by rw [Badge.low,ec]; exact e) ew z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
