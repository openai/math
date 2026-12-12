module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLift
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFort
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Disk
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellMatrices

/-!
# Certificates of geometric origin

A certificate `Fort.TrueOrigin` records that
* the native data come from cohomology. This includes:
  - Actual pathwise Betti and dR frames and periods in these
    (`ok`, including `Describes`); periods horizontal for the
    Gauss–Manin connection from the affine chart.
  - Étale monodromy representation in a corresponding frame,
    matching up at every complex point.
  - Fiber realizations in those frames at number field points.
* the satellite data come from dualizing and pulling back.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Deep MeasureET ArithKit RH Matrix Groups

/-! ## Algebraic map for the power pullback -/

variable {B C : L.Base} {k : ℕ}

structure Power.Over (h : Power B C k) where
  pull : C.line.R →+* B.line.R
  pow : pull C.line.t = B.line.t ^ k
  i : EtEmbedding ((EtSite.spMap pull) (point B)) (cx C (h.map B.anchor)).geo
  i_hom : i.hom = algebraMap qbar ℂ

variable [EtaleAnFacts]

def Power.Over.toAnchor {h : Power B C k} (w : h.Over) :
    EtPath (point C) (EtSite.spMap w.pull (point B)) :=
  (walk C h.head).trans w.i.path.symm

/-- Push-loop, using the same initial path from the old anchor. -/
def Power.Over.push {h : Power B C k} (w : h.Over) (g : Γ B) : Γ C :=
  (w.toAnchor.trans ((EtSite.spMap w.pull).sendPath g)).trans w.toAnchor.symm

omit [EtaleAnFacts] in
lemma Power.route_mem (h : Power B C k) {K : IntermediateField ℚ ℂ} (r : Route B)
    (hx : r.z ∈ K) : (h.route r).z ∈ K :=
  K.pow_mem hx k

def Power.potential {n : Type} (h : Power B C k) (N : Potential C n) : Potential B n :=
  fun r => ((k : ℂ) * r.z ^ (k-1)) • N (h.route r)

/-! ## Actual criteria -/

namespace Fort

variable (D : Fort B)

abbrev gm : Potential D.S.base D.S.indices :=
  finiteConn _ (D.S.matrix D.e)

/-- Pulled-back dual GM connection. -/
def connection : Potential B D.S.indices :=
  D.h.potential (fun r => -(D.gm r)ᵀ)

open AlgebraicGeometry in
structure FromCell (pp : PP) (L : Lift D.S.base D.S.indices) : Prop where
  ok : D.Ok
  travels : D.native.Travels
  runs : D.native.Runs D.gm
  valid : L.Valid pp D.native
  fiber [Betti.StiffGeometry]
    (K : IntermediateField ℚ ℂ) [NumberField K] (r hx) :
    L.fiber K r hx =
      (Setup.Describes.frames (z := r.x) ok.describes
        (show algebraMap K ℂ ⟨r.z, hx⟩ = r.z from rfl) r.path).sys pp K
  et :
    ∃ _ : EtCellPBC.{0}, ∃ F : Frame D.S.toStage D.S.indices, L.rho = F.rho ∧
    ∀ [Betti.StiffGeometry] (y : TracePt D.S.base.line) (r : Route D.S.base)
      (f : y.Hom (cx _ r.x)) (p : Nat.Primes) (j),
      F.basis p (leg D.S.toStage y)
        ((walk _ r.path).trans f.embedding.path.symm) j =
          (D.S.atPt y.x).BET (Sp.pt f.f) p D.S.r
            (D.S.atBasis _ _ f.map_x r.path j)

structure TrueOrigin (pp : PP) (S : Lift B D.S.indices) : Prop where
  travels : D.satellite.Travels
  runs : D.satellite.Runs D.connection
  valid : S.Valid pp D.satellite
  pullback :
    ∃ (L : Lift _ _), D.FromCell pp L ∧
      (∃ w : D.h.Over, ∀ g, S.rho g = glDual (L.rho (w.push g))) ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (r hx),
        S.fiber K r hx = (L.fiber K (D.h.route r) (D.h.route_mem r hx)).dual

end Fort
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
