module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.HodgeAPI
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.OpMT
public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
import OAI.NumberTheory.Transcendence.Geo.Kahler.GaugePolar
import OAI.NumberTheory.Transcendence.Geo.PD.GaugeTheta

/-!
# From the André MT theorem to Nori

Gauge restricts to a multiplicative operation. The Nori system for
H₁ of an abelian variety plus ℚ(1) thus has its action through
Mumford–Tate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Betti Cell Groups

namespace Andre

variable [HBFinite]

variable (P : ProjectiveRanks) (g : Gauge qbarMap)

/-- Restrict a gauge to a multiplicative operation. -/
def fromGauge (P : ProjectiveRanks) (g : Gauge qbarMap) : Op where
  act X i := LinearEquiv.ofBijective _ (g.bijective_ordinary X.alg i)
  chi := gl1 (nTate.T g)
  pull _ _ f _ y := g.ordinary_pull f y
  cup _ _ _ _ h x y := g.ordinary_cup h x y
  hyperplane ι _ _ x := by
    have h : (gl1 (nTate.T g)).val = g.chi⁻¹ := GSys.tate_gl1 _ g
    rw [h, inv_inv]
    exact g.projective_of_line (P _) g.ordinary_pline _

lemma fromGauge_act (X : SP) (i : ℤ) (x) :
    (fromGauge P g).act X i x = g.ordinary X.alg i x := rfl

lemma fromGauge_chi : (fromGauge P g).chi • (1 : GL Unit ℂ) = nTate.T g := by
  ext ⟨⟩ ⟨⟩
  change (gl1 (nTate.T g)).val * 1 = _
  rw [mul_one, gl1_val]

lemma fromGauge_gl (X : SP) {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : (single X.alg).Frames qbarMap i n) :
    (fromGauge P g).gl X (ordinaryBasis _ _ _ r.b) = r.nsys.T g :=
  Units.ext (g.toMatrix_ordinary _)

end Andre

open Andre

theorem AVGauge.assemblyStep [MumfordTate.ArchTheory] (tate : NHodgeTate)
    (P : ProjectiveRanks) (mt : OpMT) : AVGauge := by
  intro n _ _ A hA r
  rw [RSys.fullOn_iff]
  intro g
  apply RSys.mt_le_group _ id
  rw [RSys.sum_T, RSys.dual_T]
  change _ ∈ ((NSys.hodge r.nsys.dual).sum nTate.hodge).mt id
  rw [r.hodge_dual_nsys, tate]
  erw [← fromGauge_gl P g (SP.av hA) r, ← fromGauge_chi P g]
  exact mt _ hA r

end OAI.NumberTheory.Transcendence.MixedTate
