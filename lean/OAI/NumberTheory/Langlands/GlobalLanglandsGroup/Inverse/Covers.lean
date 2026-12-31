module

public import OAI.NumberTheory.Langlands.RS.IntegralFE
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Analytic
import OAI.NumberTheory.Langlands.VerticalLemmas

/-!
# Local integrals on vertical strips

To discharge the vertical growth requirements for local integrals, it suffices
to have absolute convergence. We also package simultaneous agreements with
meromorphic continuations, to allow taking infinite products without a place-dependent
half-plane restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open MeasureTheory Set Filter RS

variable {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K] {n : ℕ}
    [MeasurableSpace (MGL n K)] (μ : Measure (MGL n K))
    (W W' : MGL n K → ℂ) (Φ Φ' : (Fin n → K) → ℂ)

/-- Realized by equal-rank local integrals, on a set of vertical lines. -/
def Covers (s : Set ℝ) (I : Mer) : Prop :=
  ∀ z : ℂ, z.re ∈ s →
    Integrable (ieqFn W W' Φ z) μ ∧ I ∈ Mer.Reg z ∧ I z = ieq μ W W' Φ z

/-- Properties of a local integral and its dual used in deriving `LocalLaws`. -/
structure PairLaw (strong : Prop) (γ I I' : Mer) : Prop where
  primal : Covers μ W W' Φ (Ici (1 / 2)) I
  dual : Covers μ (tilde W) (tilde W') Φ' (Ici (1 / 2)) I'
  all (h : strong) : Covers μ W W' Φ univ I
  fe : I'.reflect 1 = γ * I

variable {μ W W' Φ Φ'} {s : Set ℝ} {I : Mer}

lemma Covers.isIntegral (h : Covers μ W W' Φ (Ici (1 / 2)) I) :
    IsIntegral .equal μ W W' Φ I :=
  (tendsto_comap.eventually (eventually_ge_atTop ((1 : ℝ) / 2))).mono fun z hz => h z hz

lemma exists_pairLaw {strong : Prop} {γ : Mer}
    (h : HasFE .equal μ W W' Φ Φ' γ)
    (hp : ∀ {I}, IsIntegral .equal μ W W' Φ I → Covers μ W W' Φ (Ici (1 / 2)) I)
    (hd : ∀ {I}, IsIntegral .equal μ (tilde W) (tilde W') Φ' I →
      Covers μ (tilde W) (tilde W') Φ' (Ici (1 / 2)) I)
    (hs : ∀ {I}, IsIntegral .equal μ W W' Φ I → strong → Covers μ W W' Φ univ I) :
    ∃ I I', PairLaw μ W W' Φ Φ' strong γ I I' := by
  obtain ⟨I, hI, hI'⟩ := h
  exact ⟨I, _, hp hI, hd hI', hs hI, by simp⟩

omit [MeasurableSpace (MGL n K)] in
private lemma dom (W W' : MGL n K → ℂ) (Φ : (Fin n → K) → ℂ) {a b : ℝ} {z : ℂ}
    (ha : a ≤ z.re) (hb : z.re ≤ b) (g : MGL n K) :
    ‖ieqFn W W' Φ z g‖ ≤ ‖ieqFn W W' Φ a g‖ + ‖ieqFn W W' Φ b g‖ := by
  rcases le_total (MGL.detNorm g) 1 with h|h
  · apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    simp only [ieqFn, norm_mul, MGL.norm_nu, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (MGL.detNorm_pos g) h ha) (by positivity)
  · rw [add_comm]
    apply le_add_of_le_of_nonneg _ (norm_nonneg _)
    simp only [ieqFn, norm_mul, MGL.norm_nu, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hb) (by positivity)

lemma Covers.on_strip (h : Covers μ W W' Φ s I) (hs : IsClosed s) : On s I where
  reg z hz := (h z hz).2.1
  poly a b := by
    refine ⟨1, eventually_verticalEnd.mpr ?_⟩
    have hk : IsCompact (s ∩ Icc a b) := isCompact_Icc.inter_left hs
    by_cases hn : (s ∩ Icc a b).Nonempty
    · obtain ⟨x, hx⟩ := hk.exists_isLeast hn
      obtain ⟨y, hy⟩ := hk.exists_isGreatest hn
      let M (g) := ‖ieqFn W W' Φ x g‖ + ‖ieqFn W W' Φ y g‖
      have hi : Integrable M μ := (h x hx.1.1).1.norm.add (h y hy.1.1).1.norm
      refine ⟨∫ g, M g ∂μ, fun z hz ht => ⟨(h z hz.1).2.1, ?_⟩⟩
      rw [(h z hz.1).2.2, zpow_one]
      refine le_trans ?_ ht
      exact norm_integral_le_of_norm_le hi (.of_forall (dom W W' Φ (hx.2 hz) (hy.2 hz)))
    · exact ⟨0, fun _ hz => (hn ⟨_, hz⟩).elim⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
