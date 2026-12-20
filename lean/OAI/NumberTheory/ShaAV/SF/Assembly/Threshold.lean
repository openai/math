module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Assembly.Threshold

/- Modified from ShaFiniteness.Assembly.Threshold; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Terminal

variable {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)]

/-- Proxy test cost on a pair of masks. `c₀`, `c` are crossing costs;
`s` is added to each as slack. `D` is summed discrepancy in reduction,
`a` is the size of the event. `g` here is the degree of the field. -/
def proxyV (u : ParamV) (s g a c₀ c D : ℝ) :=
  (2 * g * ((c₀ + s) + (c + s)) + D) / (a * u.P)

lemma proxy_smallV (hi : volume.real I ≤ 1e21)
    {u : ParamV} {s g a : ℝ} (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hga : g ≤ a * (2 * u.P / u.X ^ 60))
    {c₀ c D : ℝ → ℝ} (h₀ : SmallIntegral I c₀ (u.X ^ 52 * s))
    (hc : SmallIntegral I c (u.X ^ 52 * s))
    (hd : SmallIntegral I D (a * (s * u.P / (u.Y : ℝ) ^ 20))) :
    SmallIntegral I (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (s / (u.Y : ℝ) ^ 15) := by
  have k : Integrable (fun _ => s) (volume.restrict I) := integrable_const _
  have i₀ : Integrable (fun t => c₀ t + s) (volume.restrict I) := h₀.1.integrable.add k
  have i : Integrable (fun t => c t + s) (volume.restrict I) := hc.1.integrable.add k
  have j : Integrable (fun t => 2*g*((c₀ t+s)+(c t+s))) (volume.restrict I) :=
    (i₀.add i).const_mul _
  refine ⟨(j.add hd.1).div_const _, ?_⟩
  unfold proxyV
  rw [integral_div, integral_add j hd.1, integral_const_mul, integral_add i₀ i,
    integral_add h₀.1 k, integral_add hc.1 k, setIntegral_const, smul_eq_mul]
  money [h₀.2, hc.2, hd.2]

variable {n k : ℕ} {s : ℝ}

/-- Comparison before crossing, in raw units s. -/
def AheadV (v s z : ℝ) (c : Step n k → Bool → ℝ) :=
  v * s ≤ n * z - width * ∑ i, ∑ b, c i b

lemma aheadV {u : ParamV} (hm : MeasurableSet I) (hi : volume.real I ≤ 1e21)
    (hd : DimensionsV u n k) (hs : 0 < s)
    {z : ℝ → ℝ} (zi : IntegrableOn z I volume)
    (hz : s / (u.Y : ℝ) ^ 7 ≤ ∫ t in I, z t)
    {c : Step n k → Bool → ℝ → ℝ}
    (hc : ∀ i b, SmallIntegral I (c i b) (s / (u.Y : ℝ) ^ 15)) :
    ∃ t ∈ I, AheadV (targetV u) s (z t) (fun i b => c i b t) := by
  have j (i) : Integrable (fun t => ∑ b, c i b t) (volume.restrict I) :=
    integrable_finsetSum _ (fun _ _ => (hc i _).1)
  have js := integrable_finsetSum Finset.univ (fun i _ => j i)
  by_contra! h
  have h' (t) (ht : t ∈ I) : n * z t ≤
      targetV u * s + width * ∑ i, ∑ b, c i b t := by
    specialize h t ht
    unfold AheadV at h
    linarith only [h]
  have k₁ := setIntegral_mono_on (zi.integrable.const_mul n)
    ((integrable_const _).add (js.const_mul width)) hm h'
  simp only [Pi.add_apply] at k₁
  rw [integral_const_mul, integral_add (integrable_const _) (js.const_mul width),
    setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => j i)] at k₁
  have k₂ : (∑ i, ∫ t in I, ∑ b, c i b t) ≤ ∑ _ : Step n k, ∑ _ : Bool, s / (u.Y : ℝ) ^ 15 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [integral_finsetSum _ (fun b _ => (hc i b).1)]
    exact Finset.sum_le_sum (fun b _ => (hc i b).2)
  simp only [Step, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, hd.blocks, hd.digits] at k₂
  rw [hd.blocks] at k₁
  have h₃ := k₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k₂ width_pos.le))
  apply (not_lt_of_ge h₃)
  unfold width cutoff
  money only [hi, hs, hz]

end Assembly
end OAI.NumberTheory.ShaFiniteness
