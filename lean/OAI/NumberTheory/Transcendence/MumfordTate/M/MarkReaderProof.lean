module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Reader
public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkEtZero
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkModelApprox
import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkTieThrough

import OAI.NumberTheory.Transcendence.Deep.Et.GenHomotopy
import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Reading the beacon in the integral comparison

We show that integral approximants tied to the beacon (in universal
tray cohomology) give the period image of the Gauss étale marker, to
any finite precision. The integral setting here is crucial: on the
valuation-site side we don't restrict to the generic fiber but use
a pair, so we have maps to both generic-fiber and integral étale
sites, with a homotopy relating them.

* `pull_inj`: for coefficients pushed from valuation-site to integral
  étale, restriction to the special fiber detects cohomology by proper
  base change.
* `period_marker`: the period image in question is just the integral-
  family étale marker mapped over to valuation-site.
* `reads_tied`: by `tie_through`, the comparison can then be tested
  on the special fiber, where it is true by the tie condition.

All this is for a given coefficient evaluation map at finite
precision; see further modules in Deep.Relative for the actual
vertical period application.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open PM MumfordTate.M Beacon

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.U.base
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg vCoeffs

/-! Special-fiber detection -/

lemma res_spec {ι : Type} [LinearOrder ι] [Fintype ι] {R : Type} [CommRing R]
    [EtProperBaseChange.{1}] [StrictHenselian R] (Y : Family ι R)
    (hp : ∀ i, IsProper (Y.obj i).π)
    (A : Coeffs.{_,1} (etSitesOf Y)) (ha : ∀ i, (A.obj i).BoundedBelow)
    (ht : ∀ i, (A.obj i).IsTorsion)
    (W : Cell (Cube ι)) (n : ℤ) :
    Function.Bijective (((etMap (residueCart Y)).pullArrow A).hcell W n) := by
  refine W.qiso_cohNat (f := ((etMap (residueCart Y)).pullArrow A).rg) (fun i => ?_) n
  exact EtProperBaseChange.compare (((residueCart Y).app (W.X i)).pb)
    (isStrictCenter_closedPoint _) (isStrictCenter_closedPoint _)
    (comap_closedPoint (residue R)) (ha _) (ht _)

variable {S : Stage} {p : ℕ} [Fact p.Prime] (M : Beacon.Model S.beacon (prime p))
variable (m n : ℕ)
local notation "T" => edgeTarget S p M m n
local notation "r" => rightEt S p M
local notation "k" => etMap (residueCart (edgeRight S p M))

abbrev fromZmod : (T).cdga.ConstMap (ZMod (p^n)) :=
  (scalPlus p (.fine m) n (edgeBase S p M)).pre (PD.zmod p (gaussV p) m n)

lemma pull_inj [EtProperBaseChange.{1}] :
    Function.Injective (((k).pullArrow ((r).pushCoeffs (T).cdga.cx)).hcell S.markCell S.r) := by
  have := Stage.gaussStrict (prime p)
  refine (res_spec _ (proper_edge S p M) _ (fun i => ?_) (fun i => ?_) _ _).1
  · let B := (T).obj i
    have h : B.cdga.cx.BoundedBelow :=
      ⟨0, fun x => (B.stalk x).isGE_zero (B.stalk x).nonneg⟩
    exact h.pushCx _
  · let : ((T).obj i).cdga.cx.Scalar (ZMod (p^n)) := ((fromZmod M m n).app i).scalar
    have h : (((T).obj i).cdga.cx).KilledBy (p^n) := .of_scalar
    exact (h.push _).isTorsion (NeZero.pos _)

/-! Étale class recorded on the right -/

abbrev integralMarker : EtGroup (edgeRight S p M) S.r (ZMod (p^n)) :=
  M.beacon.strictClass (edgeModel S p M) (Stage.residue_gauss (prime p)) _

lemma gauss_marker [Stage.GaussProjection] :
    S.markCell.hcellEX _ _ _ (gaussMarker S p M n) =
      etPull (edgeCart S p M) (integralMarker M n) := by
  change etOnCube (S.fibers (PX.Xc p)) S.r _
      (((S.atPt (PX.Xc p)).etTower p S.r).proj n (S.gaussET (p := prime p) M)) = _
  rw [Stage.GaussProjection.proj S (p := prime p) M n, Stage.gaussClass, AddEquiv.apply_symm_apply]

lemma restrict_trans {J : Type} [SmallCategory J] {A : Sites J} {B : Sites J}
    {f g : A.Map B} (τ : f.Trans g) (W : Cell J) (R : Type) [AddCommGroup R] (i : ℤ) :
    f.restrict W R i = g.restrict W R i :=
  Coeffs.Arrow.cell_const_rg_H τ _ W i

lemma period_marker [Stage.GaussProjection] :
    period p (.fine m) n (edgeBase S p M) S.markCell S.r
        (1 ⊗ₜ[ℤ_[p]] gaussMarker S p M) =
      (fromZmod M m n).hcell _ _ ((r).restrict _ _ _ (integralMarker M n)) := by
  rw [period_one_tmul, CDGACoeffs.ConstMap.fromEt_hcell, gauss_marker,
    restrict_trans (rightEt_trans S p M).some]
  erw [Sites.Map.restrict_comp_apply]
  rfl

/-! Compatibility -/

abbrev edgeZar :=
  (etToZar.pre (SchemeU.plain M.G)).comp (etMap (edgeModel S p M))

abbrev edgeCenter :=
  centralMap (spCart (residueCart (edgeRight S p M)) (edgeModel S p M))
    (Stage.residue_gauss (prime p))

lemma edge_center :
    (edgeZar M).comp (k) = (ofBeacon S p M).center.comp (edgeCenter M) :=
  Sites.Map.ext (funext fun _ => TopSite.geom_ext fun _ => rfl)

variable [EtProperBaseChange.{1}] [Stage.GaussProjection] [EtCellPBC.{0}]

attribute [local instance] SchemeU.action

lemma reads_tied (x : (ofBeacon S p M).H m) (h : ModelTie M n x) :
    Reads S p M m n x := by
  intro f α hs ht
  rw [period_marker]
  let := (scalPlus p (.fine m) n (edgeBase S p M)).scalar
  refine tie_through h f.arrow (fromZmod M m n) (edgeZar M) (r)
    (Sites.Map.comp_assoc ..).symm hs.semilinear (by rwa [map_pow])
    (k) (edgeCenter M) (edge_center M) (pull_inj M m n) (integralMarker M n) ?_
  have := Stage.gaussStrict (prime p)
  exact M.beacon.strict_etLift (edgeModel S p M) (proper_edge S p M)
    (Stage.residue_gauss (prime p)) _

public theorem Reader.assemblyStep [CenterExcision] [NcfFacts] [SchemeU.Facts] : Reader := by
  constructor
  intro S p hp M I _ _ e m hm b h
  choose x hx using exists_tie (p := p) m M
  exact ⟨x, fun n => reads_tied M m n (x n) (hx n), Rel.limit M e b x hx⟩

end OAI.NumberTheory.Transcendence.Deep.Rel
