module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.WeightMonodromy.Effective
public import OAI.NumberTheory.Langlands.WeightMonodromy.Blocks
public import OAI.NumberTheory.Langlands.WeightMonodromy.ZStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Single.Edge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Locus.Decomposition
public import OAI.NumberTheory.Langlands.WeightMonodromy.MaskDefs
public import OAI.NumberTheory.Langlands.WeightMonodromy.Endpoint
public import OAI.NumberTheory.Langlands.WeightMonodromy.J
public import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AW
import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AwayMain
import OAI.NumberTheory.Langlands.WeightMonodromy.Mask.Bridge
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.EndpointProof
import OAI.NumberTheory.Langlands.FRep.LocalFrob
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.TraceClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.JordanClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.TwinClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReadyFinal
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.FRep.Geom
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Center
import OAI.NumberTheory.Langlands.GoodPrimeTrace

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

attribute [local instance]
  FRep.indGeomAPI
  weightTheorem goodPrimeTheorem singleAwayTheorem awayTheorem
  FRep.indFrobAPI weilHeightFacts edgeJordan traceTheorem
  waveReady PNT.discBound PNT.frobeniusDensity

theorem jTests : JTests := by
  exact Trace.jTests

theorem purity : Purity := by
  exact Away.Weights.purityEndpoint weightTheorem traceIndependence

theorem coinvariantBound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    (h : X.TraceOK) (b : X.IntegralBound ι E β) {v : FinPlace F} (hv : v.p.val ≠ p) :
    Single.Bound (X.wd v).coinv β := by
  exact Single.edge hv h b

theorem awayBlockTheorem : AwayBlockTheorem := by
  exact Result.aw

theorem frobeniusSemisimplicity : FrobeniusSemisimplicity := by
  exact Result.frobenius

theorem locusTheorem : Locus.Theorem := by
  exact Locus.prove frobeniusSemisimplicity (fun h => (LocalWD.Canonical.deligne _ _ h).2)

theorem awayEffective : AwayEffective := by
  exact Result.effective

theorem awayMain : AwayMain := by
  exact Result.main

theorem maskTheorem : MaskTheorem := by
  exact Mask.conclude LT.detection_final.pole LT.height_final

/-! Nonvacuity and denominator checks -/

theorem away_embeddings (p : ℕ) [Fact p.Prime] :
    Nonempty (AlgClosure ℚ →+* QpBar p) := by
  exact ⟨(IsAlgClosed.lift (R := ℚ)).toRingHom⟩

theorem away_label_sizes {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)) (hg : X.Geometric) (hs : X.Simple) :
    Fintype.card (F →+* QpBar p) = Module.finrank ℚ F ∧
      (∀ τ, (X.ht τ).card = X.dim) ∧ 0 < (Module.finrank ℚ F : ℚ) * X.dim := by
  exact ⟨NumberField.Embeddings.card _ _, hg.ht_card, by
    exact_mod_cast mul_pos (Module.finrank_pos (R := ℚ) (M := F)) hs.dim_pos⟩

/-! Weight dictionaries -/

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

theorem arithWeight_of_goodWeight (hx : X.Geometric) (hd : 0 < X.dim)
    {w : ℤ} (hw : X.GoodWeight w) : X.arithWeight = w := by
  refine Good.center ?_ hx hd hw
  intro _ _ _ _ _ _ hg hs he
  have gp := GoodPrimeTheorem.simple hg hs
  obtain ⟨n,h⟩ := gp.weight_nat he
  exact ⟨n,gp.goodWeight (by simpa using h)⟩

theorem awayBlock_twist {w : ℕ} (hx : X.TraceOK) (h : AwayBlock X w) (d : ℤ)
    {v : FinPlace F} (hv : v.p.val ≠ p) :
    ((X.tate d).wd v).Iso ((X.wd v).tate d) ∧
    ((X.tate d).wd v).Pure (w + 2 * d) ∧
    ((X.tate d).Good v → (X.tate d).WeightAt v (w + 2 * d)) := by
  have e := Single.wd_tate hv hx d
  have hp := e.pureFor_iff.mpr ((h.single v hv).pure.tate d)
  refine ⟨e,hp,fun hd => ?_⟩
  unfold FRep.WeightAt
  push_cast
  exact Result.weight_frob (hx.tate d) hd hp

end OAI.NumberTheory.Langlands.WeightMonodromy
