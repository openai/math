module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Center
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Interpolate
import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Rational
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.FRep.WeightTate
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Conclusion for good primes
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open ArithmeticGeometry.Langlands

open FRep _root_.Filter

private theorem tate_roots {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)}
    (h : ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v)) (n : ℤ) :
    ∀ᶠ v in cofinite, RootsOver ι E ((X.tate n).aFrobRoots v) := by
  filter_upwards [h,tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)] with v hv hv'
  rw [aFrobRoots_tate _ _ hv']
  intro j hj
  simpa only [map_zpow₀,map_natCast] using (hv j hj).scale (v.q ^ n)

variable [PeriodRings] [GeoAPI] [IndGeomAPI]

/-- Z:det (conditional, just as in the manuscript). -/
public theorem exists_weight [IndFrobAPI] (h : EffectiveWeight)
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (hs : X.Simple) :
    ∃ w : ℤ, X.GoodWeight w ∧ X.arithWeight = w := by
  obtain ⟨n,he⟩ := hg.exists_effective_tate
  obtain ⟨w,hw⟩ := h (hg.tate n) (hs.twist _) he
  have g := hw.tate (-n)
  rw [tate_tate,add_neg_cancel,tate_zero] at g
  exact ⟨_,g,center h hg hs.dim_pos g⟩

variable [WeilHeightFacts] [TraceTheorem] [WeightTheorem]
  (pole : LT.Pole) (height : LT.Height) (hi : Interp.Interpolate)
include pole height hi

/-- Feed interpolation to the recovery argument. -/
private theorem effective {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (hs : X.Simple) (he : X.Effective)
    (ι : AlgClosure ℚ →+* QpBar p) :
    (∃ w : ℕ, X.GoodWeight w) ∧
    (∀ᶠ v in cofinite, ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x) ∧
      ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
        ∀ᶠ v in cofinite, RootsOver ι E (X.aFrobRoots v) := by
  let f := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨W,hW,m⟩ := rational hg he hs.semisimple hs.dim_pos f
  have t : W.ρ.barRep.TraceOK := ⟨W.geom.isContinuous,W.geom.finitelyRamified,hW⟩
  obtain ⟨E,hE,r⟩ := recoverConstituents pole height t (of_interpolate hi W ι)
  obtain ⟨S,hS,k⟩ := r f
  obtain ⟨w,hw⟩ := k X hs m.isSubquotient
  have ev : ∀ᶠ v in cofinite, v ∈ S := hS
  refine ⟨⟨w,?_⟩,ev.mono fun v hv x hx => ((hw v hv).2 x hx).1,
    E,hE,ev.mono fun v hv => (hw v hv).1⟩
  unfold GoodWeight
  simp only [Int.cast_natCast]
  exact ev.mono fun v hv x hx => ((hw v hv).2 x hx).2

public theorem complete [IndFrobAPI] : GoodPrimeTheorem := by
  let j (p : ℕ) [Fact p.Prime] := (ClosureHom.of (algebraMap ℚ ℚ_[p])).bar
  have h : EffectiveWeight :=
    fun hg hs he => (effective pole height hi hg hs he (j _)).1
  constructor
  intro F _ _ p _ X hg hs
  obtain ⟨w,g,c⟩ := exists_weight h hg hs
  refine
    { weight_int := ⟨w,c⟩
      weight_nat := ?_
      field := ?_
      weight := by simpa [GoodWeight,c] using g
      integral := fun he => (effective pole height hi hg hs he (j _)).2.1 }
  · intro he
    obtain ⟨w',g'⟩ := h hg hs he
    exact ⟨w',by simpa using center h hg hs.dim_pos g'⟩
  · intro ι
    obtain ⟨n,he⟩ := hg.exists_effective_tate
    obtain ⟨E,hE,r⟩ := (effective pole height hi (hg.tate n) (hs.twist _) he ι).2.2
    exact ⟨E,hE,by simpa using tate_roots r (-n)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Good
