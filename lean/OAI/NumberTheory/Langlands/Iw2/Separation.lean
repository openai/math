module

public import OAI.NumberTheory.Langlands.Iw2.Operators
public import OAI.NumberTheory.Langlands.HilbRep.Representation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.HilbRep.Basic
import Mathlib.Tactic.Module

/-!
# Abstract gap and separation
-/

@[expose] public section

noncomputable section

/-!
## A spectral gap test
-/

namespace OAI.NumberTheory.Langlands.Iw2

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K
local notation "L" => maxK 2 K
local notation "ϖ" => uniformizer K
local notation "q" => resCard K

open scoped InnerProductSpace

attribute [local instance] residues

/-- Quadratic annihilator relation for U with roots on the circle of
radius √q. -/
def Quad {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ a b : ℂ, ‖a‖ = Real.sqrt q ∧ ‖b‖ = Real.sqrt q ∧
    ∀ x, Fixed ρ x → U ρ (U ρ x - a • x) = b • (U ρ x - a • x)

lemma Quad.of_separating
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    (h : Quad ρ')
    (hs : ∀ v : V, v ≠ 0 → ∃ f : V →ₗ[ℂ] V',
      (∀ g x, f (ρ g x) = ρ' g (f x)) ∧ f v ≠ 0) : Quad ρ := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨a, b, ha, hb, fun x hx => ?_⟩
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨f, hf, hne'⟩ := hs _ hne
  apply hne'
  simpa only [map_sub, map_smul, map_U f hf, sub_eq_zero] using h (f x) (hx.map f hf)

variable (K)

private theorem gap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (π : HilbRep G), π.Unitary →
      Quad π.rep → ∀ x, Fixed π.rep x → P π.rep x = 0 →
        ‖x‖ ≤ B * ‖π.ρ (t K) x + x‖ := by
  let r := Real.sqrt (q : ℝ)
  have hr : 1 < r := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (show (1 : ℝ) < q by exact_mod_cast one_lt_resCard K)
  let q₀ : ℝ := q
  have hq : 0 < q₀ := by dsimp [q₀]; exact_mod_cast (one_lt_resCard K).trans' zero_lt_one
  have hD : 0 < (r - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  refine ⟨(q₀ + 2 * r + 1) * (q₀ + 2) / (r - 1) ^ 2, by positivity, ?_⟩
  rintro π hu ⟨a, b, ha, hb, h⟩ x hx hp
  let z := π.rep (t K) x + x
  let y := U π.rep x - x
  have hy : y = P π.rep z - z := by
    unfold y z
    rw [map_add, P_t, hp]
    abel
  have hy_le : ‖y‖ ≤ (q₀ + 2) * ‖z‖ := by
    have hp' : ‖P π.rep z‖ ≤ (q₀ + 1) * ‖z‖ := by
      rw [P_apply]
      apply (norm_sum_le ..).trans
      simp [π.rep_apply, hu _, card_residues, q₀]
    rw [hy]
    exact (norm_sub_le ..).trans (by linarith)
  have he : ((a - 1) * (b - 1)) • x = (a + b - 1) • y - U π.rep y := by
    have := h x hx
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at this
    unfold y
    rw [map_sub, this]
    module
  have hl : (r - 1) ^ 2 * ‖x‖ ≤ ‖(a + b - 1) • y - U π.rep y‖ := by
    rw [← he, norm_smul, norm_mul, sq]
    gcongr
    · simpa [ha] using norm_sub_norm_le a 1
    · simpa [hb] using norm_sub_norm_le b 1
  rw [div_mul_eq_mul_div, mul_assoc, le_div_iff₀' hD]
  apply hl.trans
  apply (norm_sub_le ..).trans
  rw [norm_smul]
  have hu' : ‖U π.rep y‖ ≤ q₀ * ‖y‖ := by
    rw [U_apply]
    apply (norm_sum_le ..).trans
    simp [π.rep_apply, hu _, card_residues, q₀]
  have hn : ‖a + b - 1‖ ≤ 2 * r + 1 := by
    rw [two_mul]
    simpa [ha, hb] using (norm_sub_le (a + b) 1).trans
      (add_le_add_left (norm_add_le a b) _)
  apply (add_le_add (mul_le_mul_of_nonneg_right hn (norm_nonneg _)) hu').trans
  rw [← add_mul, add_comm _ q₀, ← add_assoc]
  exact mul_le_mul_of_nonneg_left hy_le (by positivity)

/-- Tests on a sum of diagonal correlations. -/
structure CorrTests {ι : Type*} (π : ι → HilbRep G) (x : ∀ i, π i)
    (N : ℕ) (m : ℝ) : Prop where
  unitary (i) : (π i).Unitary
  fixed (g) (hg : g ∈ I K) :
    HasSum (fun i => ⟪x i, (π i).ρ g (x i)⟫_ℂ) (m : ℂ)
  t_corr : HasSum (fun i => ⟪x i, (π i).ρ (t K) (x i)⟫_ℂ) (-(N : ℂ) / (N + 1) * m)
  p_zero : HasSum (fun i => ∑ z, ⟪x i, (π i).ρ (coset z) (x i)⟫_ℂ) 0

variable {K} {ι : Type*} {π : ι → HilbRep (MGL 2 K)} {x : ∀ i, π i}
  {N : ℕ} {m : ℝ}

lemma CorrTests.mass (h : CorrTests K π x N m) :
    HasSum (fun i => ‖x i‖ ^ 2) m := by
  simpa [HilbRep.ρ_one, inner_self_eq_norm_sq_to_K, sq] using
    Complex.reCLM.hasSum (h.fixed 1 (I K).one_mem)

private lemma CorrTests.x_fixed (h : CorrTests K π x N m) (i) :
    Fixed (π i).rep (x i) := by
  intro g hg
  have hh : HasSum (fun i => ‖x i - (π i).ρ g (x i)‖ ^ 2) 0 := by
    simp only [norm_sub_sq (𝕜 := ℂ), h.unitary _ _]
    have hr := Complex.reCLM.hasSum (h.fixed g hg)
    rw [Complex.reCLM_apply, Complex.ofReal_re] at hr
    rw [show (0 : ℝ) = m - 2 * m + m by ring]
    exact (h.mass.sub (hr.mul_left 2)).add h.mass
  have := congrFun ((hasSum_zero_iff_of_nonneg (fun _ => sq_nonneg _)).mp hh) i
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm

lemma CorrTests.difference (h : CorrTests K π x N m) :
    HasSum (fun i => ‖(π i).ρ (t K) (x i) + x i‖ ^ 2) (2 * m / (N + 1)) := by
  simp only [add_comm _ (x _), norm_add_sq (𝕜 := ℂ), h.unitary _ _]
  have hh := h.t_corr
  rw [show -(N : ℂ) / (N + 1) * m = (((-(N : ℝ) / (N + 1) * m) : ℝ) : ℂ) by push_cast; rfl] at hh
  have hr := Complex.reCLM.hasSum hh
  rw [Complex.reCLM_apply, Complex.ofReal_re] at hr
  rw [show 2 * m / (N + 1) = m + 2 * (-(N : ℝ) / (N + 1) * m) + m by field_simp; ring]
  exact (h.mass.add (hr.mul_left 2)).add h.mass

private lemma CorrTests.Px (h : CorrTests K π x N m) (i) : P (π i).rep (x i) = 0 := by
  let y i := P (π i).rep (x i)
  have ht : HasSum (fun i => ⟪x i, y i⟫_ℂ) 0 := by
    simpa only [y, P_apply, inner_sum, HilbRep.rep_apply] using h.p_zero
  have hxy i : ⟪y i, y i⟫_ℂ = ((q : ℂ) + 1)*⟪x i, y i⟫_ℂ := by
    change ⟪P (π i).rep (x i), y i⟫_ℂ = _
    rw [P_apply, sum_inner]
    have hf (z) : (π i).ρ (coset z)⁻¹ (y i) = y i :=
      (h.x_fixed i).fix_P _ ((L).inv_mem (coset_mem z))
    simp only [HilbRep.rep_apply, (h.unitary i).inner_left, hf]
    rw [Finset.sum_const]
    simp [card_residues]
  have hty : HasSum (fun i => ⟪y i, y i⟫_ℂ) 0 := by
    simpa only [hxy, mul_zero] using ht.mul_left ((q : ℂ) + 1)
  have hr : HasSum (fun i => ‖y i‖ ^ 2) 0 := by
    simpa [inner_self_eq_norm_sq_to_K, sq] using Complex.reCLM.hasSum hty
  have := congrFun ((hasSum_zero_iff_of_nonneg (fun _ => sq_nonneg _)).mp hr) i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)

variable (K) in
lemma corr_gap :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type} (π : ι → HilbRep G) (x : ∀ i, π i)
        N m, CorrTests K π x N m →
        ∀ i, Quad (π i).rep →
          ‖x i‖ ^ 2 ≤ C * ‖(π i).ρ (t K) (x i) + x i‖ ^ 2 := by
  obtain ⟨B, -, hB⟩ := gap K
  refine ⟨B ^ 2, sq_nonneg _, ?_⟩
  intro ι π x N m h i hq
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (hB _ (h.unitary i) hq _ (h.x_fixed i) (h.Px i)) 2

end OAI.NumberTheory.Langlands.Iw2

/-!
## Simultaneous local separation

Suppose one transfers prescribed correlations on the finite group-side
and infinity-side into a sum of diagonal correlations. Then one can
find a common summand passing both local tests:
* an integral against h at infinity is nonzero;
* no tempered-type quadratic relation on finite Iwahori invariants.

Use compactness/exhaustion to handle the possibly noncompact test at
infinity. This file has an abstract test input consisting just of h and
the target correlation g.
-/

namespace OAI.NumberTheory.Langlands.Iw2

open MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

local notation "G" => MGL 2 K

open _root_.MeasureTheory Filter
open scoped Topology

variable {H : Type} [TopologicalSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {μ : Measure H} {h g : H → ℂ}

variable (K)

def Works (μ : Measure H) (h g : H → ℂ) (m : ℝ) (C : Set H) (N : ℕ) : Prop :=
  ∀ (ι : Type) (π : ι → HilbRep G) (x : ∀ i, π i),
    CorrTests K π x N m →
    ∀ (F : ι → H → ℂ),
      (∀ i, Continuous (F i)) →
      (∀ i s, ‖F i s‖ ≤ ‖x i‖ ^ 2) →
      (∀ s ∈ C, HasSum (fun i => F i s) (g s)) →
      ∃ i, ¬Quad (π i).rep ∧ ∫ s, h s * F i s ∂μ ≠ 0

private theorem approximate (m : ℝ) (hh : Integrable h μ) :
    ∃ D : ℝ, ∀ N C, ¬Works K μ h g m C N →
      ∃ f : H → ℂ, Continuous f ∧ (∀ s, ‖f s‖ ≤ m) ∧ (∀ s ∈ C, ‖f s - g s‖ ≤ 1 / (N + 1)) ∧
        ‖∫ s, h s * f s ∂μ‖ ≤ D * (1 / (N + 1)) := by
  classical
  obtain ⟨B, hB, hgap⟩ := corr_gap K
  let T := (∫ s, ‖h s‖ ∂μ)
  have ht : 0 ≤ T := integral_nonneg fun _ => norm_nonneg _
  refine ⟨(T * B) * (2 * m), fun N C hw => ?_⟩
  unfold Works at hw
  push Not at hw
  obtain ⟨ι, π, x, hx, F, hc, hn, hF, hq⟩ := hw
  have hm : Tendsto (fun S : Finset ι => ∑ i ∈ S, ‖x i‖ ^ 2) atTop (𝓝 m) := hx.mass
  obtain ⟨S, hS⟩ := (hm.eventually (lt_mem_nhds
    (show m - 1 / (N + 1) < m from sub_lt_self _ (by positivity)))).exists
  refine ⟨fun s => ∑ i ∈ S, F i s, continuous_finsetSum _ (fun i _ => hc i), fun s => ?_,
    fun s hs => ?_, ?_⟩
  · exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ => hn i s).trans
      (sum_le_hasSum S (fun _ _ => sq_nonneg _) hx.mass))
  · have hz : Tendsto (fun S : Finset ι => ∑ i ∈ S, F i s) atTop (𝓝 (g s)) := hF s hs
    rw [norm_sub_rev]
    apply le_of_tendsto ((hz.sub_const _).norm)
    filter_upwards [eventually_ge_atTop S] with S' hSS'
    rw [← Finset.sum_sdiff_eq_sub hSS']
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum fun i _ => hn i s).trans
    rw [Finset.sum_sdiff_eq_sub hSS']
    have hS' := sum_le_hasSum S' (fun _ _ => sq_nonneg _) hx.mass
    linarith
  · have hl i s : ‖h s * F i s‖ ≤ ‖h s‖ * ‖x i‖ ^ 2 := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hn i s) (norm_nonneg _)
    have hi i : Integrable (fun s => h s * F i s) μ :=
      (hh.norm.mul_const _).mono'
        (hh.aestronglyMeasurable.mul (hc i).aestronglyMeasurable)
        (Eventually.of_forall (hl i))
    have hb i : ‖∫ s, h s * F i s ∂μ‖ ≤ T * B * ‖(π i).ρ (t K) (x i) + x i‖ ^ 2 := by
      by_cases hiq : Quad (π i).rep
      · rw [mul_assoc]
        apply le_trans _ (mul_le_mul_of_nonneg_left (hgap π x N m hx i hiq) ht)
        dsimp [T]
        rw [← integral_mul_const]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono (hi i).norm (hh.norm.mul_const _) (hl i))
      · rw [hq i hiq, norm_zero]; positivity
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ (fun _ _ => hi _)]
    apply (norm_sum_le ..).trans
    apply (Finset.sum_le_sum fun i _ => hb i).trans
    rw [← Finset.mul_sum, mul_assoc (T * B) (2 * m), ← div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (sum_le_hasSum S (fun _ _ => sq_nonneg _) hx.difference) (by positivity)

theorem separation [SigmaCompactSpace H] (m : ℝ) (hh : Integrable h μ)
    (hn : (∫ s, h s * g s ∂μ) ≠ 0) :
    ∃ C, IsCompact C ∧ ∃ N, Works K μ h g m C N := by
  by_contra! hw
  obtain ⟨D, hD⟩ := approximate K (g := g) m hh
  choose f hc hm hg hf using fun N =>
    hD N (compactCovering H N) (hw _ (isCompact_compactCovering H N) _)
  have ht (s) : Tendsto (fun N => f N s) atTop (𝓝 (g s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := exists_mem_compactCovering s
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hg n s (compactCovering_subset H hn hN)
  have hlim := tendsto_integral_of_dominated_convergence (fun s => ‖h s‖ * m)
    (fun N => hh.aestronglyMeasurable.mul (hc N).aestronglyMeasurable)
    (hh.norm.mul_const m) (fun N => Eventually.of_forall fun s => by
      simpa [norm_mul] using mul_le_mul_of_nonneg_left (hm N s) (norm_nonneg (h s)))
    (Eventually.of_forall fun s => (ht s).const_mul (h s))
  have hlim' : Tendsto (fun N : ℕ => D * (1 / (N + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul D
  exact (norm_pos_iff.mpr hn).not_ge (le_of_tendsto_of_tendsto' hlim.norm hlim' hf)

end OAI.NumberTheory.Langlands.Iw2
