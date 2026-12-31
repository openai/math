module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Grid

/-!
# Linear rates and fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift


set_option autoImplicit false

open Real Filter Topology

namespace Horizon

variable {I : Type} {s : Horizon I} {f g : I → ℝ} {a b : ℝ}

theorem Rate.congr (hf : s.Rate a f) (h : ∀ᶠ i in s.F, g i = f i) : s.Rate a g := by
  constructor
  · filter_upwards [hf.pos, h] with i hp hi
    rwa [hi]
  · apply hf.lim.congr'
    filter_upwards [h] with i hi
    rw [hi]

theorem Up.mul_const (hf : s.Up a f) (c : ℝ) : s.Up a (fun i => f i * c) := by
  simpa only [add_zero] using hf.mul (s.const c)

variable (s)

def Pace (a : ℝ) (f : I → ℝ) : Prop :=
  Tendsto (fun i => f i / s.T i) s.F (𝓝 a)

theorem flat (c) : s.Pace 0 (fun _ => c) := s.small c

theorem rate_if_tends (hf : Tendsto f s.F (𝓝 a)) (ha : 0 < a) : s.Rate 0 f :=
  ⟨hf.eventually (lt_mem_nhds ha), (hf.log ha.ne').div_atTop s.tends⟩

variable {s}

theorem Rate.pace (hf : s.Rate a f) : s.Pace a (fun i => log (f i)) :=
  hf.lim

namespace Pace

theorem tends (hf : s.Pace a f) : Tendsto (fun i => f i / s.T i) s.F (𝓝 a) := hf

theorem normed (hf : s.Pace a f) :
    Tendsto (fun i => (s.T i)⁻¹ * f i) s.F (𝓝 a) := by
  simpa only [← div_eq_inv_mul] using hf.tends

theorem rate (hf : s.Pace a f) (ha : 0 < a) : s.Rate 0 f := by
  have h := (s.rate_if_tends hf ha).mul s.T_rate
  rw [add_zero] at h
  apply h.congr
  filter_upwards [s.large 0] with i hi
  exact (div_mul_cancel₀ _ hi.ne').symm

theorem add (hf : s.Pace a f) (hg : s.Pace b g) :
    s.Pace (a+b) (fun i => f i + g i) := by
  simpa only [Pace, add_div] using hf.tends.add hg.tends

theorem sub (hf : s.Pace a f) (hg : s.Pace b g) :
    s.Pace (a-b) (fun i => f i - g i) := by
  simpa only [Pace, sub_div] using hf.tends.sub hg.tends

theorem cmul (hf : s.Pace a f) (c : ℝ) :
    s.Pace (c*a) (fun i => c * f i) := by
  simpa only [Pace, mul_div_assoc] using hf.tends.const_mul c

theorem geo (hf : s.Pace a f) (hg : s.Pace b g) :
    s.Pace (√(a*b)) (fun i => √(f i * g i)) := by
  apply (hf.tends.mul hg.tends).sqrt.congr'
  filter_upwards [s.large 0] with i hi
  rw [div_mul_div_comm, ← sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hi.le]

theorem congr (hf : s.Pace a f) (h : ∀ i, g i = f i) : s.Pace a g :=
  (funext h).symm ▸ hf

theorem le_rate (hf : s.Pace a f) (hg : s.Rate b g) (hb : 0 < b) :
    ∀ᶠ i in s.F, f i ≤ g i := by
  obtain ⟨c, hc⟩ := exists_gt a
  filter_upwards [hf.tends.eventually (gt_mem_nhds hc), s.large 0,
    (s.T_rate.up.const_mul c).le hg hb] with i h hi h'
  exact ((div_lt_iff₀ hi).mp h).le.trans h'

end Pace

theorem entropy {M : I → ℕ} {δ : I → ℝ} {m d : ℝ}
    (hf : s.Rate a f) (hg : s.Rate b g)
    (hM : s.Rate m (fun i => M i)) (hd : s.Rate d δ) (hd₀ : d < 0) (hp : 0 < m+d) :
    ∀ᶠ i in s.F, f i ≤ g i * (1 + δ i) ^ M i := by
  have h := (hf.pace.sub hg.pace).le_rate
    (hM.mul (hd.div (s.pos_rate (a := 2) (by norm_num)))) (by rwa [sub_zero])
  filter_upwards [hf.pos, hg.pos, hd.pos, hd.up.le (s.pos_rate one_pos) hd₀, h]
    with i hf hg hd u h
  have p : 0 < 1 + δ i := by positivity
  rw [← log_le_log_iff hf (by positivity), log_mul hg.ne' (pow_pos p _).ne', log_pow,
    ← sub_le_iff_le_add']
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (le_log_one_add_of_nonneg hd.le)
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hd,u]

end Horizon
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
