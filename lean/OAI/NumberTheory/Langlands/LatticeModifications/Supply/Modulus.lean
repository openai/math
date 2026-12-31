module

import Mathlib.Algebra.Module.Pi
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-!
# Uniform volume estimates and rank bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply


open Filter
open scoped Topology

/-- Coarse uniform bound on a width box. -/
theorem bounded_width {τ : Type*} [TopologicalSpace τ] {S : Set τ}
    (hc : IsCompact S) {f : τ × (Col → ℝ) → ℝ} (hf : Continuous f) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ S, ∀ y, 0 ≤ y → (∀ c, y c ≤ R) → |f (x,y)| ≤ K := by
  have a : IsCompact (S ×ˢ (Set.Icc 0 (fun _ : Col => R))) := hc.prod isCompact_Icc
  obtain ⟨K,h⟩ := (a.image hf.abs).bddAbove
  refine ⟨max 1 K, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro x hx y hy k
  exact (h ⟨(x,y),⟨hx,hy,k⟩,rfl⟩).trans (le_max_right ..)

/-- Modulus for positive width changes inside a box. -/
theorem width_modulus {τ : Type*} [TopologicalSpace τ] {S : Set τ}
    (hc : IsCompact S) {f : τ × (Col → ℝ) → ℝ} (hf : Continuous f) (R : ℝ)
    {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y z, 0 ≤ y → (∀ c, y c ≤ R) →
      0 ≤ z → (∀ c, z c ≤ δ) → |f (x,y+z) - f (x,y)| ≤ ε := by
  let C := S ×ˢ (Set.Icc 0 (fun _ : Col => R) ×ˢ Set.Icc 0 (fun _ : Col => (1:ℝ)))
  have a : IsCompact C := hc.prod (isCompact_Icc.prod isCompact_Icc)
  let g (p : (τ × (Col → ℝ) × (Col → ℝ)) × ℝ) :=
    |f (p.1.1,p.1.2.1+p.2 • p.1.2.2) - f (p.1.1,p.1.2.1)|
  have h : Continuous g := by unfold g; fun_prop
  obtain ⟨U,V,_,v,r,s,t⟩ := generalized_tube_lemma a (isCompact_singleton (x := 0))
    ((isOpen_Iio (a := ε)).preimage h) (by
      rintro ⟨p,t⟩ ⟨_,(k : t = 0)⟩
      simpa [k,g] using e)
  obtain ⟨δ,d,dV⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ∈ V from
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (v.mem_nhds (s (Set.mem_singleton 0))))).exists
  replace d : 0 < δ := d
  refine ⟨δ,d,?_⟩
  intro x hx y z hy k hz l
  have hz' : δ⁻¹ • z ≤ fun _ => 1 := by
    intro c; simpa [d.ne'] using mul_le_mul_of_nonneg_left (l c) (inv_nonneg_of_nonneg d.le)
  have hz0 : 0 ≤ δ⁻¹ • z :=
    fun c => mul_nonneg (inv_nonneg_of_nonneg d.le) (hz c)
  have u : g ((x,y,δ⁻¹ • z),δ) < ε :=
    t ⟨r ⟨hx,⟨hy,k⟩,hz0,hz'⟩,dV⟩
  simpa [g,smul_smul,d.ne'] using u.le

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {K : I → Kit} {F : Face} {s : I → Scale}
variable {b : ∀ i, Book (N i) Token} {c : ∀ i, Cost (N i)} {vol : (Col → ℝ) → ℝ}

theorem width_bound (v : Continuous vol) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y, 0 ≤ y → (∀ c, y c ≤ R) → |vol y| ≤ M := by
  obtain ⟨M,p,h⟩ := bounded_width (τ := Unit) isCompact_univ
    (v.comp continuous_snd) R
  exact ⟨M,p,h () trivial⟩

theorem Positive.rank_bound (p : Positive U K F s b c vol) (R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in U.f, ∀ A m, TestWord F (K i) R A m →
      (c i).rank ((b i).v A) ≤ M * (s i).unit m := by
  obtain ⟨M,hM,h⟩ := width_bound p.continuous R
  obtain ⟨η,_,r,g⟩ := p.checks R 1 1 zero_lt_one zero_lt_one
  refine ⟨M+1, by positivity,g.mono ?_⟩
  intro i hi A m a
  rw [← div_le_iff₀ ((s i).unit_pos _)]
  linarith only [(abs_le.mp (hi.rank a)).2,
    (abs_le.mp (h _ a.toBox.widthR_nonneg a.bound)).2]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
