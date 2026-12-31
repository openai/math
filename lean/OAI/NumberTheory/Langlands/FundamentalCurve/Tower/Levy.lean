module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push.PushBasic
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Limit proposition, some consequences
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open _root_.MeasureTheory TimeGroup

variable [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

/-- The Lévy decomposition for the full wave on cylindrical tests.
Evaluate the Hessian at *any* Lie quotient carrying the test.
See also the later no-diffusion result. -/
theorem levy {f : TimeGroup T.K → ℂ} (hf : CylTest f) (hs : ∀ z, f z⁻¹ = f z)
    (h0 : f 1 = 0) (q : LieQuotient T.K)
    (g : TimeGroup q.G → ℂ) (hg : f = g ∘ map q.proj) :
    IsGroupTest g ∧ Integrable f (Wave.omega T.K) ∧
      Wave.L T.K f = (∫ z, f z ∂(Wave.omega T.K)) +
        (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.lieWave (T.motion q).retainedᶜ (T.motion q).law).diff g := by
  subst f
  have hg := (cylTest_map_iff q.proj q.proj_surjective).mp hf
  have gs : ∀ z, g z⁻¹ = g z := by
    intro z
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective z
    simpa using hs x
  have g0 : g 1 = 0 := by simpa using h0
  refine ⟨hg, Wave.Laws.basic.integrable hf hs h0, ?_⟩
  rw [(push q).dist_eq (cylTest_iff.mpr hg)]
  simp only [Function.comp_apply]
  rw [(push q).integral_comp hg.continuous g0]
  exact ((motion_wave q).decomp hg gs g0).2

theorem L_unique {D : (TimeGroup T.K → ℂ) → ℂ}
    (h : ∀ (q : LieQuotient T.K) (g : TimeGroup q.G → ℂ),
      IsGroupTest g → D (g ∘ map q.proj) = Wave.L q.G g)
    {f} (hf : CylTest f) :
    D f = Wave.L T.K f := by
  obtain ⟨q, g, hg, rfl⟩ := hf.eventually.exists
  exact (h q g hg).trans ((push q).dist_eq (cylTest_iff.mpr hg)).symm

theorem omega_unique (μ : Measure (TimeGroup T.K)) (h0 : μ {1} = 0)
    (h : ∀ q : LieQuotient T.K, mapOffOne (map q.proj) μ = Wave.omega q.G) :
    μ = Wave.omega T.K :=
  (measure_ext_proj Wave.Laws.basic.finite h0
    (fun q => (push q).omega_eq.trans (h q).symm)).symm

theorem cofinal_chain : ∃ q : ℕ → LieQuotient T.K, Monotone q ∧ ∀ r, ∃ n, r ≤ q n :=
  LieQuotient.exists_cofinal _

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
