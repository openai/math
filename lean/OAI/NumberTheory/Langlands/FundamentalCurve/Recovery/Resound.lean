module

public import OAI.NumberTheory.Langlands.Harmonic.Basic
import OAI.NumberTheory.Langlands.PeterWeylDual
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentTypes

/-!
# Spectral topology recovery (intermediate claims of fc:rec:topology)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

open Filter Topology

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)


theorem threshold [Nontrivial H] (z : TimeGroup K) (a : ℝ) (ha : 0 < a) :
    (∀ x, Tendsto (fun n : ℕ => (((a : ℂ) • H.pull z)^n) x) atTop (𝓝 0)) ↔
      a < (Real.exp (z.1.toAdd / 2))⁻¹ := by
  let r := Real.exp (z.1.toAdd / 2)
  have hr : 0 < r := Real.exp_pos _
  let p := (a : ℂ) • H.pull z
  have norm (n : ℕ) (x) : ‖(p^n) x‖ = (a * r)^n * ‖x‖ := by
    have one y : ‖p y‖ = a * (r * ‖y‖) := by
      simp [p,r,Harmonic.pull,norm_smul,H.unitary _ _, abs_of_pos ha,-Complex.ofReal_exp]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, one, ih, pow_succ']
      simp only [mul_assoc]
  change (∀ x, Tendsto (fun n : ℕ => (p^n) x) atTop (𝓝 0)) ↔ a < r⁻¹
  simp_rw [tendsto_zero_iff_norm_tendsto_zero (E := H), norm]
  rw [← one_div, lt_div_iff₀ hr]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : H)
    have hb := (h x).div_const ‖x‖
    simp only [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx),
      zero_div, tendsto_pow_atTop_nhds_zero_iff] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  · intro h x
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).mul_const ‖x‖

variable [CompactSpace K] [IsTopologicalGroup K]

def Report : Prop :=
  IsClosedEmbedding (fun z : TimeGroup K => (z.1, fun x => H.ρ z⁻¹ x))

theorem report (h : Function.Injective fun k : K => H.ρ (1,k)) :
    Report H := by
  let f := fun z : TimeGroup K => (z.1, fun x => H.ρ z⁻¹ x)
  have c : Continuous f :=
    continuous_fst.prodMk (continuous_pi fun x => (H.continuous_ρ x).comp continuous_inv)
  have p : IsProperMap f :=
    isProperMap_of_comp_of_t2 c continuous_fst isProperMap_fst_of_compactSpace
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap c ?_ p.isClosedMap
  rintro ⟨t,k⟩ ⟨s,l⟩ e
  obtain rfl : t = s := congrArg Prod.fst e
  have u : H.ρ (t,k)⁻¹ = H.ρ (t,l)⁻¹ := by
    ext x
    exact congrFun (congrArg Prod.snd e) x
  have : k⁻¹ = l⁻¹ := by
    apply h
    simpa [← map_mul] using congrArg (H.ρ (t,1) * ·) u
  rw [inv_inj.mp this]


variable [T2Space K] [MeasurableSpace K] [Wave K] [Wave.Laws K]
  [Wave.Realizes H.toHilbRep]

/-- The deck topology is initial for time and the unitary action
(for the strong operator topology). Together with `threshold`. -/
theorem report_wave : Report H ∧ Nontrivial H := by
  refine ⟨report H ?_, Wave.Realizes.nontrivial H.toHilbRep⟩
  intro k l h
  change H.ρ (1,k) = H.ρ (1,l) at h
  by_contra hn
  obtain ⟨u, hu⟩ := exists_udual_separates hn
  apply hu
  apply (Matrix.toLpLinAlgEquiv 2).injective
  change u.act k = u.act l
  obtain ⟨f,t,hf⟩ := Wave.Realizes.exists_emb H.toHilbRep u
  apply LinearMap.ext
  intro x
  apply f.injective
  simpa [hf] using DFunLike.congr_fun h (f x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
