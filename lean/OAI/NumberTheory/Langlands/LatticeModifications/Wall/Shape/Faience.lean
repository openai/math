module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cruise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course.Current

import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
Universal tablet: one copy for any valid lease stage.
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

variable [S.River] [S.CruiseLaw] [S.Tidy] [ChartDimAPI R.k]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E]
variable {S} {f : X ⟶ S.atlas l}
variable (hx : Cup.Thin (S.gd l) (S.overhead l) f)
variable {b : Badge S (baseAlg R.k)} {x : X (baseAlg R.k)} (e : b.low l = f.app x)
variable {w : pt R.k ⟶ S.poles} (ew : b.pole = w.app ()) (hw : S.WithinCores w a)
variable {q : Eon} (v : q.Valid S a) (h : (l : ℕ∞) ≤ q.l)

include hx e ew hw
omit [MarkerOrientation R.p R.k R.n R.E] [ChartChow R.k] [Good (pt R.k)] in
lemma stamp_factors :
    ∃ d : S.lease q.t v.fits w ⟶ pb (S.forget h) f, d ≫ pb.fst .. = pb.snd .. := by
  let u := pb.snd (S.shore q.t q.m w) (S.run v.fits)
  suffices ∃ g, g ≫ f = u ≫ S.forget h from
    let ⟨_,eq⟩ := this
    ⟨pb.lift _ _ eq.symm, pb.lift_fst ..⟩
  have c := (S.cruise_lease v.safe hw v.fits).1.charted
  apply hx.closed.exists_lift c.reduced
  rintro _ ⟨z,rfl⟩
  by_contra bad
  have o := hx.closed.finiteMap.universallyClosed.isClosedMap.isClosed_range
  obtain ⟨d,hd⟩ := c.exists_ratPt ((o.preimage
    (continuous_ptMap (u ≫ S.forget h))).isOpen_compl.isLocallyClosed) ⟨z,bad⟩
  obtain ⟨y,hy⟩ := jet_surj v.fits.right_pos d.val.2
  obtain ⟨b',hb',_⟩ := ridgePoint v.safe hw v.fits d (jet ⊤ y) (by simpa only [forgetJet] using hy)
  obtain ⟨u₀,h₀,ha⟩ := (b.pole_eq_iff b').mp (ew.trans hb'.pole.symm)
  let z : (S.gd l).arr (baseAlg R.k) := ⟨b.low l,_,h₀.lower le_top⟩
  have r := hx.stable (ratPt z)
  rw [ptMap_ratPt,ptMap_ratPt] at r
  change ratPt (b.low l) ∈ _ ↔ ratPt ((h₀.lower le_top).act (b.low l)) ∈ _ at r
  rw [← b.low_act _ h₀, ← ha, ← b'.forget_low h, hb'.low, e] at r
  apply hd
  change ptMap _ _ ∈ Set.range _
  rw [ptMap_ratPt]
  exact r.mp ⟨_,ptMap_ratPt f x⟩

variable [S.PortLaw] [DockOrientLaws R]
variable [ChowPointAPI R.k]
variable [CycleAPI R.k] [ECyAPI R.k] [ChartNormalization R.k]

lemma exists_tabletAt [NeZero l] : ∃ c, S.tabletAt f b w v h c := by
  obtain ⟨d,r⟩ := stamp_factors hx e ew hw v h
  have cd := (S.cruise_lease v.safe hw v.fits).1
  have deg : (S.targetOrient q.t v.fits w).HasDegree (-S.overhead q.l) := by
    have a := (S.strong_passOrient v.safe hw).degree.thenAs
      ((River.bridge v.fits).base (S.board_isPullback _ v.fits w).flip).degree (S.board_pass ..)
    ring_nf at a ⊢
    exact a
  have mem : S.stampClass q.t v.fits w ∈ grade _ (S.overhead q.l) := by
    simpa [stampClass] using deg.eval ChowPointAPI.duality.degree
  obtain ⟨z,hz⟩ := ECy.exists_eval_id cd mem
  let k := S.stampCount q.t v.fits w b
  have kp : 0 < k := by
    change 0 < Nat.card (Badge.Dots ..)
    have := Badge.dots_finite v.safe hw v.fits b
    exact Nat.card_pos_iff.mpr ⟨⟨b.stamper _ v.fits () ew,rfl⟩,this⟩
  have bij := ((River.forget h (S:=S)).base (pb.isPullback _ f)).cap_bij
    hx.charted hx.dim (m:=S.overhead q.l) (by omega)
  obtain ⟨c,hc⟩ := bij.2 ((k : ℚ)⁻¹ • ECy.push d z)
  exact ⟨c,d,r,z,hz,by rw [hc,smul_inv_smul₀ (by positivity)]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
