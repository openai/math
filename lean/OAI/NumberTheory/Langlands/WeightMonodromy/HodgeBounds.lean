module

public import OAI.NumberTheory.Langlands.PolygonMore
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Finite
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Bounds
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Further
import OAI.NumberTheory.Langlands.WeightMonodromy.Polygon.Lift
import OAI.NumberTheory.Langlands.WeightMonodromy.LabelsFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Components
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.ArithmeticGeometry.Langlands.GlobalClosure
import OAI.ArithmeticGeometry.Langlands.LocalFinal
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.LocalReciprocityClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical
open scoped Geo.Canonical

/-- Theorem C. -/
theorem hodgeAPI : HodgeAPI := by
  have := localReciprocity
  have := weightMonodromy
  have := localAvatar
  have := avatarAPI
  have := Polygon.invariantLift
  have := labelledAPI
  exact Polygon.hodgeAPI

theorem hodgeMoreAPI : HodgeMoreAPI := by
  have := hodgeAPI
  have := localReciprocity
  have := weightMonodromy
  have := localAvatar
  have := Polygon.invariantLift
  have := localAvatarInertia
  have := unramifiedComparison
  have := goodPrimeTheorem
  have := goodPrimeConsequences
  have := PNT.frobeniusDensity
  exact Polygon.hodgeMoreAPI


/-- The unramified Fontaine–Mazur consequence (over the algebraic closure). -/
theorem unramifiedFontaineMazur : UnramifiedFontaineMazur := by
  have := localAvatarInertia
  have := unramifiedComparison
  have := goodPrimeTheorem
  have := goodPrimeConsequences
  have := PNT.frobeniusDensity
  intro _ _ _ _ _ X
  exact Polygon.ufm X

/-- Specialize also to coefficients in finite extensions. -/
theorem unramifiedFontaineMazur_finite
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {k : Type} [NormedField k] [NormedAlgebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (X : FRep k (AbsGal F)) (hc : X.IsContinuous) (hf : X.FinitelyRamified)
    (hu : ∀ v : FinPlace F, v.p.val = p → X.UnramifiedAt v) :
    (Set.range X.ρ).Finite := by
  let i : k →ₐ[ℚ_[p]] QpBar p := IsAlgClosed.lift
  let f := i.toRingHom
  have h := unramifiedFontaineMazur (X.map f)
    (hc.map f i.toLinearMap.continuous_of_finiteDimensional)
    ((X.finitelyRamified_map_iff f).mpr hf)
    (fun v hv => (X.unramifiedAt_map_iff f).mpr (hu v hv))
  let g := Function.invFun (X.map f).ρ
  refine (h.image (X.ρ ∘ g)).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨_, Set.mem_range_self σ, LinearMap.ext fun x => X.injective_toMap f ?_⟩
  have e : (X.map f).ρ (g ((X.map f).ρ σ)) = (X.map f).ρ σ := Function.apply_invFun_apply
  rw [Function.comp_apply, ← X.ρ_toMap, e, X.ρ_toMap]

end OAI.NumberTheory.Langlands.WeightMonodromy
