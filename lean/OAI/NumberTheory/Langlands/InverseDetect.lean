module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Pole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Covers
public import OAI.NumberTheory.Langlands.RS.PairAPI
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Detecting a pole by a uniform-estimate violation

Bridge from analytic estimate to pole criterion. In the estimate the spectral
constituent runs through an arbitrary list of shifted cuspidals and we quantify over
all zeta data satisfying certain laws. The remaining task will be to violate the
estimate by specific spectral and zeta data.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Filter
open scoped ENNReal

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinPlace F)}

namespace EulerData

lemma HasGrowth.exists_of_outside {D E : EulerData F} {a : ℝ} (h : D.HasGrowth a)
    (hr : ∀ v ∉ S, E.roots v = D.roots v) :
    ∃ a', E.HasGrowth a' := by
  classical
  let P : EulerData F := { E with roots := fun v ↦ if v ∈ S then E.roots v else 0 }
  have eq (v) (hv : v ∉ S) : P.roots v = 0 := ite_eq_right hv
  obtain ⟨b, hb⟩ := exists_growth_finite S eq
  refine ⟨_, ((h.omit S).mul_max hb).congr_roots (funext fun v ↦ ?_)⟩
  rw [roots_mul, roots_omit]
  by_cases hv : v ∈ S
  · simp [hv, P]
  · rw [eq v hv, hr v hv, ite_eq_right hv, add_zero]

end EulerData

namespace GlobalLanglandsGroup.Inverse

variable {n : ℕ} {π : AutoFamily F n}

variable (S π) in
/-- The uniform energy estimate. -/
def Estimate (b : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) (_hs : ∀ i, 0 < s.size i)
    (τ : ∀ i, UCusp F (s.size i)) (t : ι → ℝ) (_ht : ∀ i, |t i| < 1 / 2)
    (Z Z' : Place F → Mer) (η : Place F → ℂ),
    LocalLaws S (fun i ↦ π.pair (τ i).loc) t
      (fun i v ↦ RS.pairGamma (π v) ((τ i).loc v)) Z Z' η →
      ∀ c f f', IsUnfolded f c Z → IsUnfolded f' c Z' →
        energy f (1 - 2 * b) ≤ C * energy f' (1 + 2 * b)

lemma Test.sphericalAE (h : Test S π) : π.SphericalAE :=
  (show ∀ᶠ v in cofinite, v ∉ S from
    S.finite_toSet.subset (fun _ h ↦ not_not.mp h)).mono h.outside

section Detection

variable [NeZero n] [RS.PairTheory F]

/-- If no uniform estimate works then we can detect a pole. -/
lemma Test.detection (h : Test S π)
    (ha : AnalyticUpper) (hr : Ramanujan F n)
    (hsph : ∀ (m : ℕ) [NeZero m] (τ : UCusp F m), τ.loc.SphericalAE)
    (hc : ∀ (m : ℕ) [NeZero m], m ≤ n → ∀ τ : UCusp F m, OnCircle S (π.pair τ.loc))
    (hv : ∃ᶠ b in atTop, ∀ C, C ≠ ⊤ → ¬ Estimate S π b C) :
    Detection S π := by
  have law (m : ℕ) [NeZero m] (hm : m ≤ n) (τ : UCusp F m) :=
    RS.PairTheory.law π τ.loc h.tempered (hr _ (by exact_mod_cast hm) τ)
      h.sphericalAE (hsph m τ)
  refine ⟨?_, ?_⟩
  · intro m _ hm τ E hE
    exact (law _ hm τ).tempered.growth.exists_of_outside hE
  intro B
  by_contra! no
  obtain ⟨b, hb, C, hC, hest⟩ := (hv.and_eventually (ha F S n B)).exists
  apply hb C hC
  intro ι _ _ s hs τ t ht Z Z' η laws c f f' hu hu'
  have ho (i) : NeZero (s.size i) := ⟨(hs i).ne'⟩
  choose E hE hE' using fun i ↦ no (s.size i) (s.size_le i) inferInstance (τ i)
  refine hest _ E t _ (fun i v ↦ RS.pairEpsilon (π v) ((τ i).loc v)) Z Z' η c f f'
    ?_ ht (fun i ↦ hc _ (s.size_le i) _) hE hE' ?_ laws hu hu'
  · calc
      Fintype.card ι = ∑ _ : ι, 1 := by simp
      _ ≤ ∑ i, s.size i := Finset.sum_le_sum fun i _ ↦ hs i
      _ = n := s.total
  · intro i
    have h := law _ (s.size_le i) (τ i)
    exact ⟨h.gamma, h.norm, h.cofinite, h.total⟩

end Detection

open _root_.MeasureTheory RS

variable (μ : (v : Place F) → Measure (MGL n v.Comp))
  (W W' : (v : Place F) → MGL n v.Comp → ℂ)
  (Φ Φ' : (v : Place F) → (Fin n → v.Comp) → ℂ)

/-- Scalar coefficient's Laplace transform given by local integrals. -/
structure Unfolds (c : ℂ) (f : ℝ → ℂ) : Prop where
  continuous : Continuous f
  eq :
    ∀ᶠ z in comap Complex.re atTop,
      (∀ v, Integrable (ieqFn (W v) (W' v) (Φ v) z) (μ v)) →
      ∀ l, HasProd (fun v ↦ ieq (μ v) (W v) (W' v) (Φ v) z) l →
        Integrable (fun x => f x * Complex.exp (z * x)) ∧
        (∫ x, f x * Complex.exp (z * x)) = c * l

variable {μ W W' Φ Φ'} {f f' : ℝ → ℂ} {c : ℂ}

lemma Unfolds.isUnfolded (h : Unfolds μ W W' Φ c f) {Z : Place F → Mer}
    (hz : ∀ v, Covers (μ v) (W v) (W' v) (Φ v) (Set.Ici (1 / 2)) (Z v)) :
    IsUnfolded f c Z := by
  refine ⟨h.continuous, ?_⟩
  filter_upwards [h.eq, tendsto_comap.eventually (eventually_ge_atTop ((1 : ℝ) / 2))]
    with z he hz'
  intro l hl
  exact he (fun v ↦ (hz v z hz').1) l (hl.congr_fun (fun v ↦ (hz v z hz').2.2.symm))

def Strong (S : Finset (FinPlace F)) : Place F → Prop
  | .finite v => v ∈ S
  | .infinite _ => False

lemma Estimate.apply {b : ℝ} {C : ℝ≥0∞}
    (e : Estimate S π b C)
    {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι) (hs : ∀ i, 0 < s.size i)
    (τ : ∀ i, UCusp F (s.size i)) (t : ι → ℝ) (ht : ∀ i, |t i| < 1 / 2)
    (hu : Unfolds μ W W' Φ c f)
    (hu' : Unfolds μ (fun v ↦ tilde (W v)) (fun v ↦ tilde (W' v)) Φ' c f')
    (η : Place F → ℂ) (hp : ∀ v, ‖η v‖ = 1)
    (hl : ∀ v, ∃ I I',
      PairLaw (μ v) (W v) (W' v) (Φ v) (Φ' v) (Strong S v)
        (Mer.const (η v) * (↑(∏ i, (pairGamma (π v) ((τ i).loc v)).translate (t i)) : Mer))
        I I')
    (hg : ∀ᶠ v : FinPlace F in cofinite,
      η v = 1 ∧ ∀ᶠ z in comap Complex.re atTop,
        ieq (μ v) (W v) (W' v) (Φ v) z =
          (∏ i, ((π.pair (τ i).loc).localFactor v).translate (t i)) z) :
    energy f (1 - 2 * b) ≤ C * energy f' (1 + 2 * b) := by
  choose Z Z' h using hl
  refine e s hs τ t ht Z Z' η {
    right := fun v ↦ (h v).primal.on_strip isClosed_Ici
    dual := fun v ↦ (h v).dual.on_strip isClosed_Ici
    stronger := fun v hv ↦ ((h v).all hv).on_strip isClosed_univ
    fe := fun v ↦ (h v).fe
    phase := hp
    good := ?_ } c f f' (hu.isUnfolded fun v ↦ (h v).primal) (hu'.isUnfolded fun v ↦ (h v).dual)
  rw [Place.eventually_iff_finite]
  filter_upwards [hg] with v hv
  refine ⟨hv.1, Mer.ext_right ?_⟩
  filter_upwards [hv.2, (h v).primal.isIntegral] with z hv hz
  exact hz.2.2.trans hv

end GlobalLanglandsGroup.Inverse
end OAI.NumberTheory.Langlands
