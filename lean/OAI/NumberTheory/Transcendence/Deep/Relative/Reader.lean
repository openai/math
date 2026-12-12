module

public import OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
public import OAI.NumberTheory.Transcendence.Deep.Integral.PrimitiveSpec

/-!
# Reader input for vertical period evaluation

To compare marking series and marking classes we use approximants
in integral model U. In addition to the convergence requirement
in the Gauss field, we ask that at precision n, reducing the nth
approximant by any admissible coefficient evaluation yields the
period class of the étale marker.

Here we test on the valuation site of a particular pair: generic
side the family at Gauss, integral side its extension over the Gauss
valuation ring via the beacon model. Therefore the geometric map
to that model already factors via the integral side.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Filter
open scoped Topology TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MumfordTate.M PM

variable {J : Type} [SmallCategory J]

def pairOf {F G : J ⥤ Scheme.{0}} (f : F ⟶ G) : J ⥤ PairScheme where
  obj i := .mk (f.app i)
  map u := ⟨F.map u, G.map u, f.naturality u⟩
  map_id _ := Arrow.hom_ext _ _ (F.map_id _) (G.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _ (F.map_comp _ _) (G.map_comp _ _)

variable (S : Stage) (p : ℕ) [Fact p.Prime] (M : Beacon.Model S.beacon (prime p))

abbrev gaussV := Stage.gaussRing (prime p)

abbrev edgeRight := S.modelFiber M (Stage.gaussS (prime p))

abbrev edgeModel := S.toModel M (Stage.gaussS (prime p))

abbrev edgeCart := S.modelCartTo M _ (Stage.gaussIncl_s (prime p))

def edge := pairOf (edgeCart S p M).toNat

def edgeBase : ValBase (edge S p M) (gaussV p) :=
  .mk (fun i => ((edgeRight S p M).obj i).π) (fun f => ((edgeRight S p M).map f).over)

instance edge_valOK (i) : ValOK p ((edge S p M).obj i) :=
  .of_field p ((S.fibers (PX.Xc p)).obj i).π

lemma proper_edge (i) : IsProper ((edgeRight S p M).obj i).π := by
  have := M.projective i
  exact MorphismProperty.of_isPullback (P := @IsProper) ((edgeModel S p M).app i).pb
    (IsProjective.isProper _)

lemma edge_sq (i) :
    ((edge S p M).obj i).hom ≫ (edgeBase S p M).π i =
      ((S.fibers (PX.Xc p)).obj i).π ≫ Sp.map (Stage.gaussIncl (prime p)) :=
  ((edgeCart S p M).app i).over

lemma good_edge : Good (edgeBase S p M) S.markCell := by
  intro x
  let Y := (S.fibers (PX.Xc p)).obj (S.markCell.X x)
  exact ⟨⟨Y.π, _, (edge_sq S p M _).symm⟩, inferInstanceAs (IsSFT Y.π),
    proper_edge S p M _, rfl⟩

lemma edge_comp_model (i) :
    ((edge S p M).obj i).hom ≫ ((edgeModel S p M).app i).hom =
      (((ofBeacon S p M).pointCart (S.at_aff (PX.Xc p))).app i).hom :=
  NatTrans.congr_app ((S.modelCartTo_comp M _ (Stage.gaussIncl_s (prime p))).trans
    (ChartModel.beacon_pointCart M (PX.Xc p)).symm) i

def rightEt : (valSites.pre (edge S p M)).Map (Beacon.etSitesOf (edgeRight S p M)) :=
  valRight.pre (edge S p M)

def edgeSites : (valSites.pre (edge S p M)).Map (LogFam.sites (SchemeU.fam M.G)) :=
  (etToZar.pre (SchemeU.plain M.G)).comp
    ((Beacon.etMap (edgeModel S p M)).comp (rightEt S p M))

lemma rightEt_trans : Nonempty ((rightEt S p M).Trans
    ((Beacon.etMap (edgeCart S p M)).comp (toEt (edge S p M)))) :=
  ⟨valEtTrans.restrict (edge S p M)⟩

abbrev gaussMarker : S.markCell.ETZX (left (edge S p M)) p S.r :=
  S.markCell.mapETZX (S.fibers (PX.Xc p)) (SFT.forget _) p S.r
    (S.gaussET (p := prime p) M)

abbrev edgeTarget (m n : ℕ) :=
  vPlus p (.fine m) n (edge S p M)

/-- Test of the approximant against admissible specializations. -/
def Reads (m n : ℕ) (x : (ofBeacon S p M).H m) : Prop :=
  ∀ (f : CDGACoeffs.Map (edgeSites S p M) ((ofBeacon S p M).tray m).cdga
        (edgeTarget S p M m n).cdga)
    (α : ℤ[X] →+* PD p (gaussV p) m n),
    (SchemeU.scal M.G m).Maps (scalPlus p (.fine m) n (edgeBase S p M)) α f.arrow →
    α X ^ n = 0 →
    f.hcell S.markCell S.r x =
      period p (.fine m) n (edgeBase S p M) S.markCell S.r (1 ⊗ₜ[ℤ_[p]] gaussMarker S p M)

class Reader : Prop where
  approx (S : Stage) (p : ℕ) [Fact p.Prime] (M : Beacon.Model S.beacon (prime p))
    {I : Type} [Fintype I] [DecidableEq I] (e : S.C.AffBasis S.r I)
    (m : ℕ) [NeZero m] (b : Bound S S.C.aff m) (h : S.Fortified (prime p)) :
    ∃ x : ℕ → (ofBeacon S p M).H m, (∀ n, Reads S p M m n (x n)) ∧
      ∀ i, Tendsto (fun n => aeval (PX.Xk p)
        (e.repr ((ofBeacon S p M).toBundle b (x n)) i))
        atTop (𝓝 (PX.eval p (S.series e i)))

end OAI.NumberTheory.Transcendence.Deep.Rel
