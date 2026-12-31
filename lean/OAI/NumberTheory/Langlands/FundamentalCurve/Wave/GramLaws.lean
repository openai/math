module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Probe.Gram
public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Glues.GlueLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.GlueBasic
import OAI.NumberTheory.Langlands.UDual.DualDescent
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.URep.CylChar

/-! The Gram gap before second countability. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Function _root_.MeasureTheory TimeGroup

variable {K G : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [w : Wave K]

variable (K) in
structure GramLaws : Prop where
  finite : FiniteOffOne (omega K)
  off {f : TimeGroup K → ℂ} : CylTest f → 1 ∉ tsupport f →
    L K f = ∫ z, f z ∂omega K
  marginal :
    ((omega K).map (fun z => z.1.toAdd)).restrict (Set.Ioi 0) = betaMeasure Set.univ
  gap (b : Probe) {ρ σ : UDual K} {C : ℝ} :
    b.cost ρ ≤ C → b.cost σ ≤ C → σ.dim = ρ.dim → ρ ≠ σ → ∀ R : ℝ,
    b.pole R - b.pole 0 + 2 * (ρ.dim : ℝ)^2 * (b.scalar K - 4*C) ≤
      b.gram ρ ρ R - b.gram ρ σ R

namespace Push

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [Wave G] {p : K →ₜ* G}

lemma scalar (h : Push p) (b : Probe) : b.scalar K = b.scalar G :=
  congrArg Complex.re (h.dist_eq (cylTest_of_time b.smooth b.compact))

lemma cost (h : Push p) (hs : Surjective p) (b : Probe) (ρ : UDual G) :
    b.cost (ρ.comp p hs) = b.cost ρ := by
  have e : CylTest (fun z : TimeGroup G => b.φ z.1.toAdd * ρ.char z.2) :=
    (cylTest_of_time b.smooth b.compact).mul_right ρ.urep.cylSmooth_char_snd
  unfold Probe.cost
  rw [UDual.dim_comp, h.scalar, ← h.dist_eq e]
  simp only [UDual.char_comp]
  rfl

lemma gram (h : Push p) (hs : Surjective p) (b : Probe) (ρ σ : UDual G) (R : ℝ) :
    b.gram (ρ.comp p hs) (σ.comp p hs) R = b.gram ρ σ R := by
  unfold Probe.gram
  rw [← h.dist_eq (b.cylTest_gram _ _ _)]
  unfold Probe.gramTest
  simp only [UDual.char_comp]
  rfl

end Push

theorem Glues.gramLaws [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
    [V : ∀ q : LieQuotient K, Wave q.G]
    (h : Glues V w) (laws : ∀ q : LieQuotient K, Laws q.G) :
    GramLaws K where
  finite := h.finite
  off := h.off fun q => (laws q).basic
  marginal := h.marginal laws
  gap := by
    intro b ρ σ C
    obtain ⟨q, ⟨τ, rfl⟩, ξ, rfl⟩ := (ρ.eventually_comp_proj.and σ.eventually_comp_proj).exists
    have := laws q
    rw [(h.push q).cost, (h.push q).cost, UDual.dim_comp, UDual.dim_comp, (h.push q).scalar]
    intro hτ hξ hd hn R
    rw [(h.push q).gram, (h.push q).gram]
    exact b.gram_gap τ ξ hτ hξ hd (by rintro rfl; exact hn rfl) R

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
