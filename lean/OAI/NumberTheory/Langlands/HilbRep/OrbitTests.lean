module

public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.HilbRep.Mode
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import OAI.NumberTheory.Langlands.HilbRep.Attains
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.HilbRep.Unitary.AverageMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-!
# Exact orbit projection and diagonal test

An integrable signal whose samples on the occurring modes are identity
on one pair, zero elsewhere, acts by orthogonal projection to that pair
(provided modes span densely and that pair has finite dimension).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory ArithmeticIntersections TimeGroup
open scoped InnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Algebraic sum of two mode spaces. -/
abbrev pairSpace (H : HilbRep (TimeGroup G)) (p q : TimeMode G) :=
  H.mode p ⊔ H.mode q

namespace Unitary

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : HilbRep (TimeGroup G)} {p q : TimeMode G}
  (hu : H.Unitary) {f : TimeGroup G → ℂ} (hf : Integrable f (kappa G))

include hu hf

lemma timeAverage_mode_eq {z : TimeGroup G} (hp : sample f p.1 p.2 = p.ρ z) :
    H.mode p ≤ LinearMap.eqLocus (H.timeAverage f).toLinearMap (H.ρ z).toLinearMap := by
  rw [isotypic_le_iff]
  intro u x
  change H.timeAverage f (u x) = H.ρ z (u x)
  rw [sample_eq_fourier hf] at hp
  rw [hu.timeAverage_from hf]
  change p.urep.fourier _ f = _ at hp
  rw [hp]
  exact u.apply_act z x

lemma timeAverage_pair_eq {z : TimeGroup G} (hp : sample f p.1 p.2 = p.ρ z)
    (hq : sample f q.1 q.2 = q.ρ z) {v} (hv : v ∈ H.pairSpace p q) :
    H.timeAverage f v = H.ρ z v :=
  (sup_le (hu.timeAverage_mode_eq hf hp) (hu.timeAverage_mode_eq hf hq)) hv

lemma timeAverage_mode_zero (hp : sample f p.1 p.2 = 0) :
    H.mode p ≤ (H.timeAverage f).ker := by
  rw [isotypic_le_iff]
  intro u x
  change H.timeAverage f (u x) = 0
  rw [sample_eq_fourier hf] at hp
  rw [hu.timeAverage_from hf]
  change p.urep.fourier _ f = _ at hp
  rw [hp, map_zero, LinearMap.zero_apply, map_zero]

lemma timeAverage_projection (hd : H.DenseModes)
    [(H.pairSpace p q).HasOrthogonalProjection]
    (hp : sample f p.1 p.2 = 1) (hq : sample f q.1 q.2 = 1)
    (hh : ∀ r : TimeMode G, r ≠ p → r ≠ q → H.mode r ≠ ⊥ → sample f r.1 r.2 = 0) :
    H.timeAverage f = (H.pairSpace p q).starProjection := by
  let S := LinearMap.eqLocus (H.timeAverage f).toLinearMap
    (H.pairSpace p q).starProjection.toLinearMap
  have hin : H.pairSpace p q ≤ S := by
    rw [← map_one p.ρ] at hp
    rw [← map_one q.ρ] at hq
    intro x hx
    change H.timeAverage f x = (H.pairSpace p q).starProjection x
    rw [hu.timeAverage_pair_eq hf hp hq hx, Submodule.starProjection_eq_self_iff.mpr hx,
      map_one]
    rfl
  have hS : (⨆ r, H.mode r) ≤ S := by
    refine iSup_le fun r => ?_
    by_cases hr : r = p ∨ r = q
    · rcases hr with rfl | rfl
      · exact le_sup_left.trans hin
      · exact le_sup_right.trans hin
    obtain ⟨hrp, hrq⟩ := not_or.mp hr
    by_cases hz : H.mode r = ⊥
    · rw [hz]; exact bot_le
    have ho : H.mode r ⟂ H.pairSpace p q :=
      Submodule.isOrtho_sup_right.mpr ⟨hu.orthogonal_mode hrp, hu.orthogonal_mode hrq⟩
    intro x hx
    change H.timeAverage f x = (H.pairSpace p q).starProjection x
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr (ho hx)]
    exact hu.timeAverage_mode_zero hf (hh _ hrp hrq hz) hx
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal (t := {v | H.timeAverage f v = (H.pairSpace p q).starProjection v})
    hS (isClosed_eq (by fun_prop) (by fun_prop)) (hd x)

lemma mem_pairSpace_of_coefficient (hd : H.DenseModes)
    [(H.pairSpace p q).HasOrthogonalProjection]
    (hr : ∀ z, (f z).im = 0)
    (hp : sample f p.1 p.2 = 1) (hq : sample f q.1 q.2 = 1)
    (hh : ∀ r : TimeMode G, r ≠ p → r ≠ q → H.mode r ≠ ⊥ → sample f r.1 r.2 = 0)
    (x : H) (L : Matrix (Fin p.dim) (Fin p.dim) ℂ →ₗ[ℝ] ℝ)
    (hx : ∀ z, (⟪x, H.ρ z x⟫_ℂ).re = L (p.ρ z)) :
    x ∈ H.pairSpace p q := by
  let B := Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)
  let S := H.pairSpace p q
  have e : B (S.starProjection x) = L (sample f p.1 p.2) := by
    dsimp only [S]
    rw [← hu.timeAverage_projection hf hd hp hq hh, hu.timeAverage_apply hf,
      ← B.integral_comp_comm (hu.integrable_timeAverage hf x),
      sample_eq_fourier hf, URep.fourier]
    refine Eq.trans ?_ (L.toContinuousLinearMap.integral_comp_comm
      (p.urep.integrable_fourier hf))
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change B (f z • H.ρ z⁻¹ x) = L (f z • p.ρ z⁻¹)
    have hz : ((f z).re : ℂ) = f z := by apply Complex.ext <;> simp [hr]
    rw [← hz, Complex.coe_smul, Complex.coe_smul, map_smul, map_smul, ← hx]
    rfl
  have ex : B x = L 1 := by simpa [B] using hx 1
  let y := x - S.starProjection x
  have hy : (⟪x, y⟫_ℂ).re = 0 := by
    change B (x - S.starProjection x) = 0
    rw [map_sub, ex, e, hp, sub_self]
  have hy' : ⟪S.starProjection x, y⟫_ℂ = 0 :=
    S.sub_starProjection_mem_orthogonal x _ (S.starProjection_apply_mem _)
  have hy'' : ‖y‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪x - S.starProjection x, y⟫_ℂ).re = 0
    rw [inner_sub_left, hy', sub_zero, hy]
  exact Submodule.starProjection_eq_self_iff.mp
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy''))).symm

end Unitary
end OAI.NumberTheory.Langlands.HilbRep

end
end

/-!
# Upper bound and saturation via orbit tests

Abstract interface between exact wave construction (which supplies
`OrbitTests`) and Bessel. The dimension calculation is real, so no
type classification is needed.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory TimeGroup ArithmeticIntersections Filter Topology Module

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Integrable selectors at chosen costs, approximated by admissible profiles.
The supplied pairing function will be duality. -/
def OrbitTests (H : HilbRep (TimeGroup G))
    (Reg : Profile G → Prop) (cost : Profile G → ℝ)
    (dual : TimeMode G → TimeMode G) (a : TimeMode G → ℝ) : Prop :=
  ∀ (p : TimeMode G) (z : TimeGroup G), ∃ f : TimeGroup G → ℂ,
    Integrable f (kappa G) ∧ (∀ x, (f x).im = 0) ∧
    sample f p.1 p.2 = p.ρ z ∧
    sample f (dual p).1 (dual p).2 = (dual p).ρ z ∧
    (∀ r : TimeMode G, r ≠ p → r ≠ dual p → 0 < a r → sample f r.1 r.2 = 0) ∧
    ∃ P : ℕ → Profile G, (∀ n, Reg (P n)) ∧
      Tendsto (fun n => cost (P n)) atTop (𝓝 (a p)) ∧
      ∀ x, Tendsto (fun n => (P n).mean H x) atTop (𝓝 (H.timeAverage f x))

attribute [local instance] InnerProductSpace.complexToReal

namespace OrbitTests

variable {H : HilbRep (TimeGroup G)}
  {Reg : Profile G → Prop} {cost : Profile G → ℝ}
  {dual : TimeMode G → TimeMode G} {a : TimeMode G → ℝ}
  (h : H.OrbitTests Reg cost dual a) (hu : H.Unitary)
  (hb : ∀ P, Reg P → H.Bessel P (cost P))

include h hu hb

lemma card_le (p : TimeMode G) {ι : Type} [Fintype ι]
    {e : ι → H} (he : Orthonormal ℝ e) (hm : ∀ i, e i ∈ H.pairSpace p (dual p)) :
    Fintype.card ι ≤ 4 * a p := by
  obtain ⟨f, hf, _, hp, hq, _, P, hr, hc, hav⟩ := h p 1
  have hl (i : ι) : Tendsto (fun n => ‖(P n).mean H (e i)‖ ^ 2) atTop (𝓝 1) := by
    simpa [hu.timeAverage_pair_eq hf hp hq (hm i), he.norm_eq_one] using (hav (e i)).norm.pow 2
  have hs := le_of_tendsto_of_tendsto'
    (tendsto_finsetSum Finset.univ (fun i _ => hl i)) (hc.const_mul 4)
    (fun n => hb _ (hr n) he)
  simpa using hs

omit h hu hb in
private lemma fd_aux (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ}
    (hc : ∀ (n : ℕ) (e : Fin n → E), Orthonormal ℝ e → n ≤ c) :
    FiniteDimensional ℝ E ∧ finrank ℝ E ≤ c := by
  suffices FiniteDimensional ℝ E from
    ⟨this, hc _ _ (stdOrthonormalBasis ℝ E).orthonormal⟩
  let b := Free.chooseBasis ℝ E
  rcases finite_or_infinite (Free.ChooseBasisIndex ℝ E) with h | h
  · exact Module.Finite.of_basis b
  obtain ⟨n, hn⟩ := exists_nat_gt c
  let i := Infinite.natEmbedding (Free.ChooseBasisIndex ℝ E)
  let f := i ∘ (Fin.val : Fin n → ℕ)
  have hf := b.linearIndependent.comp f (i.injective.comp Fin.val_injective)
  let S := Submodule.span ℝ (Set.range (b ∘ f))
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have he := S.subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℝ S).orthonormal
  have hs : finrank ℝ S = n := (finrank_span_eq_card hf).trans (Fintype.card_fin n)
  exact (not_le_of_gt hn (hs ▸ hc _ _ he)).elim

theorem upper (p : TimeMode G) :
    FiniteDimensional ℂ (H.pairSpace p (dual p)) ∧ finrank ℝ (H.pairSpace p (dual p)) ≤ 4 * a p := by
  let S := (H.pairSpace p (dual p)).restrictScalars ℝ
  obtain ⟨hfd, hc⟩ := fd_aux S (c := 4 * a p) (fun n e he => by
    simpa using h.card_le hu hb p (S.subtypeₗᵢ.orthonormal_comp_iff.mpr he)
      (fun i => (e i).property))
  have : FiniteDimensional ℝ (H.pairSpace p (dual p)) := hfd
  exact ⟨Module.Finite.of_restrictScalars_finite ℝ _ _, hc⟩

lemma active (p : TimeMode G) (hp : H.mode p ≠ ⊥) : 0 < a p := by
  obtain ⟨hfd, hc⟩ := h.upper hu hb p
  have : Nontrivial (H.pairSpace p (dual p)) :=
    Submodule.nontrivial_iff_ne_bot.mpr (fun hh => hp (le_bot_iff.mp (le_sup_left.trans_eq hh)))
  have : FiniteDimensional ℝ (H.pairSpace p (dual p)) := FiniteDimensional.trans ℝ ℂ _
  have hpos : 0 < finrank ℝ (H.pairSpace p (dual p)) := finrank_pos
  have hp4 : 0 < 4 * a p := lt_of_lt_of_le (by exact_mod_cast hpos) hc
  linarith

lemma exact_size (hd : H.DenseModes) (p : TimeMode G)
    (ha : 0 < a p → H.Attains p (4 * a p)) :
    (finrank ℝ (H.pairSpace p (dual p)) : ℝ) = 4 * a p := by
  obtain ⟨hfd, hc⟩ := h.upper hu hb p
  refine le_antisymm hc ?_
  by_cases hp : 0 < a p
  swap
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hp)) (by positivity)
  obtain ⟨ι, _, e, he, hi, hm⟩ := ha hp
  obtain ⟨f, hf, hr, hp, hq, hz, _⟩ := h p 1
  rw [map_one] at hp hq
  have hmem (i) : e i ∈ H.pairSpace p (dual p) := by
    obtain ⟨L, hL⟩ := hm i
    exact hu.mem_pairSpace_of_coefficient hf hd hr hp hq
      (fun r nr mr neo => hz r nr mr (h.active hu hb _ neo)) _ L hL
  let S := (H.pairSpace p (dual p)).restrictScalars ℝ
  have : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ ℂ (H.pairSpace p (dual p))
  apply le_trans he
  have leS : Submodule.span ℝ (Set.range e) ≤ S :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have le := Submodule.finrank_mono leS
  rw [finrank_span_eq_card hi] at le
  change (Fintype.card ι : ℝ) ≤ finrank ℝ S
  exact_mod_cast le

theorem denseWaves (hd : H.DenseModes)
    (ha : ∀ p, 0 < a p → H.Attains p (4 * a p)) :
    H.DenseWaves Reg cost := by
  intro S hS hs
  have hall : (⨆ p, H.mode p).restrictScalars ℝ ≤ S := by
    rw [Submodule.restrictScalars_iSup, iSup_le_iff]
    intro p
    let V := (H.pairSpace p (dual p)).restrictScalars ℝ
    have := (h.upper hu hb p).1
    have : FiniteDimensional ℝ V :=
      FiniteDimensional.trans ℝ ℂ (H.pairSpace p (dual p))
    have hq : (finrank ℝ V : ℝ) = 4 * a p := h.exact_size hu hb hd _ (ha _)
    let b := stdOrthonormalBasis ℝ V
    have hm (i) : (b i : H) ∈ S := by
      apply hs (V.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal) _ i
      intro z
      obtain ⟨f, hf, _, hp, hr, _, P, hP, hc, hav⟩ := h p z
      refine ⟨P, hP, ?_, fun j => ?_⟩
      · rw [Fintype.card_fin, hq, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
        exact hc
      · change Tendsto _ _ (𝓝 (H.ρ z (b j)))
        rw [← hu.timeAverage_pair_eq hf hp hr (b j).property]
        exact hav _
    intro x hx
    have hx' : x ∈ V :=
      (le_sup_left : H.mode p ≤ H.pairSpace p (dual p)) hx
    have : (⟨x, hx'⟩ : V) ∈ S.comap V.subtype := by
      rw [← b.sum_repr ⟨x, hx'⟩]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (show b i ∈ _ from hm i))
    exact this
  exact top_unique (fun x _ => closure_minimal hall hS (hd x))

end OrbitTests

end OAI.NumberTheory.Langlands.HilbRep
