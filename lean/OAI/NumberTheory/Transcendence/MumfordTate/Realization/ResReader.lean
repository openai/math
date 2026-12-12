module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-! # Readers commute with restriction of gauges -/

public section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate
open Groups Cell

variable {k l : Type} [Field k] [Field l]
  {s : k →+* ℂ} {t : l →+* ℂ} {u : k →+* l}

theorem FrameRule.Natural.res_reader [Frames.Existence]
    {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I}
    (hR : R.Natural) (ht : LandsIn t K) (hu : t.comp u = s)
    (a : RSys.Gen K I) :
    Gauge.res u hu (R.reader t a) = R.reader s a := by
  refine Gauge.ext (funext fun X => funext fun i => LinearMap.ext fun x => ?_)
  apply ((X.isCart_bc _).pullHC_bijective hu i).injective
  rw [Gauge.pull_res]
  obtain ⟨m,⟨r⟩⟩ := X.exists_frames s i
  obtain ⟨n,⟨r'⟩⟩ := (X.bch (Sp.map u)).exists_frames t i
  have hs : LandsIn s K := hu ▸ fun _ => ht _
  have e := (hR.along ht (X.bc _) hu r r').gen_comm a
  rw [← hR.gl_reader ht, ← hR.gl_reader hs, Gauge.val_gl, Gauge.val_gl,
    Along.pullMat, ← LinearMap.toMatrix_bc, BaseGauge.matrix, BaseGauge.matrix,
    LinearMap.toMatrix_square_iff] at e
  exact (e x).symm

theorem res_hodgeGauge [ArchTheory] (hu : t.comp u = s) (x : HT) :
    Gauge.res u hu (hodgeGauge t x) = hodgeGauge s x :=
  (archRule_natural ⊤).res_reader .top hu (.inl x)

theorem res_jumpGauge [ArchTheory] {K} (ht : LandsIn t K) (hu : t.comp u = s)
    {σ : GalC} (hσ : Fixes σ K) :
    Gauge.res u hu (jumpGauge t σ) = jumpGauge s σ :=
  (archRule_natural K).res_reader ht hu (.inr ⟨σ,hσ⟩)

end OAI.NumberTheory.Transcendence.MumfordTate
