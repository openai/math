module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CanonicalExtension.Monodromy

/-!
Analytic descent of a gauge. See `Canonical` for the application.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open scoped Topology Matrix.Norms.Elementwise
open Matrix Filter Monodromy

namespace Canonical

open Groups
local notation "high" => comap Complex.im atTop

variable {n : Type} [Fintype n] [DecidableEq n]

open Function.Periodic

lemma q_tendsto {d : ℕ} (hd : 0 < d) : Tendsto (qCover d) high (𝓝 0) :=
  (qParam_tendsto (by exact_mod_cast hd)).mono_right nhdsWithin_le_nhds

lemma q_period {d : ℕ} (hd : 0 < d) (z : ℂ) : qCover d (z+d) = qCover d z := by
  unfold qCover qParam
  push_cast
  rw [mul_add, add_div, mul_div_cancel_right₀ _ (by exact_mod_cast hd.ne'),
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma high_nat (k : ℕ) : Tendsto (fun z : ℂ => z+k) high high := by
  simp [tendsto_comap_iff, Function.comp_def, tendsto_comap]

lemma high_neBot : (comap Complex.im atTop).NeBot :=
  (invQParam_tendsto zero_lt_one).neBot

lemma of_punctured {P : ℂ → Prop} (h₀ : P 0)
    (h : ∀ᶠ q in 𝓝[≠] 0, P q) : ∀ᶠ q in 𝓝 0, P q := by
  filter_upwards [eventually_nhdsWithin_iff.mp h] with q hq
  exact if e : q = 0 then e ▸ h₀ else hq e

lemma descend_scalar (f : ℂ → ℂ) (hper : Function.Periodic f 1)
    (hdiff : ∀ᶠ z in high, DifferentiableAt ℂ f z)
    (ht : Tendsto (fun z => qCover 1 z * f z) high (𝓝 0)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z, g (qCover 1 z) = f z := by
  let F (z : ℂ) := qCover 1 z * f z
  have hper' : Function.Periodic F ((1 : ℕ) : ℝ) := by
    intro z
    rw [Complex.ofReal_natCast]
    unfold F
    rw [q_period zero_lt_one, Nat.cast_one, hper z]
  have h₁ : 0 < ((1 : ℕ) : ℝ) := by simp
  have hdiff' : ∀ᶠ z in high, DifferentiableAt ℂ F z := by
    filter_upwards [hdiff] with z hz
    exact (differentiable_qParam z).mul hz
  have hzero : ZeroAtFilter high F := ht
  let G := cuspFunction ((1 : ℕ) : ℝ) F
  have hG : G 0 = 0 := cuspFunction_zero_of_zero_at_inf h₁ hzero
  refine ⟨dslope G 0, ?_, fun z => ?_⟩
  · have hn : {q | DifferentiableAt ℂ G q} ∈ 𝓝 0 := of_punctured
      (differentiableAt_cuspFunction_zero h₁ hper' hdiff' hzero.boundedAtFilter)
      (eventually_differentiableAt_cuspFunction_nhds_ne_zero h₁ hper' hdiff')
    exact ((Complex.differentiableOn_dslope hn).mpr (fun _ hq =>
      (show DifferentiableAt ℂ G _ from hq).differentiableWithinAt)).analyticAt hn
  · apply mul_left_cancel₀ (show qCover 1 z ≠ 0 from qParam_ne_zero _)
    have hget : G (qCover 1 z) = F z := eq_cuspFunction h₁.ne' hper' z
    simpa only [sub_zero, hget, hG, smul_eq_mul] using sub_smul_dslope G 0 (qCover 1 z)

omit [DecidableEq n] in
lemma descend (f : ℂ → Matrix n n ℂ) (hper : Function.Periodic f 1)
    (hdiff : ∀ᶠ z in high, DifferentiableAt ℂ f z)
    (ht : Tendsto (fun z => qCover 1 z • f z) high (𝓝 0)) :
    ∃ g : ℂ → Matrix n n ℂ, AnalyticAt ℂ g 0 ∧ ∀ z, g (qCover 1 z) = f z := by
  change ℂ → n → n → ℂ at f
  have h (i j : n) := descend_scalar (fun z => f z i j) (by intro z; dsimp; rw [hper z])
    (hdiff.mono fun _ hz => differentiableAt_pi.mp (differentiableAt_pi.mp hz i) j)
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j)
  choose g hg hfg using h
  refine ⟨fun q => of fun i j => g i j q, ?_, fun z => Matrix.ext fun i j => hfg i j z⟩
  change AnalyticAt ℂ (fun q i j => g i j q) 0
  exact analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mpr (hg i))

variable {d : ℕ}

lemma decay (hd : 0 < d) (r : ℤ) (i j : Fin d) :
    Tendsto (fun z => qCover 1 z * phase d r i (-z) * phase d r j z)
      high (𝓝 0) := by
  let k := d + j.val - i.val
  have hk : k ≠ 0 := by unfold k; omega
  have hk' : (k:ℂ) = (d:ℂ) + j.val - i.val := by
    unfold k; rw [Nat.cast_sub (by omega),Nat.cast_add]
  have eq (z : ℂ) :
      qCover 1 z * phase d r i (-z) * phase d r j z = qCover d z ^ k := by
    unfold phase qCover qParam
    push_cast
    rw [←Complex.exp_add, ←Complex.exp_add, ←Complex.exp_nat_mul, hk']
    congr 1
    have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp; ring
  simp_rw [eq]
  simpa only [zero_pow hk] using (q_tendsto hd).pow k

variable {S : Matrix n n ℂ} {f : ℂ → Matrix n n ℂ}

def shift (S : Matrix n n ℂ) (d : ℕ) (r : ℤ) (f : ℂ → Matrix n n ℂ) (z : ℂ) :=
  twist S d r (-z) * f z * twist S d r z

lemma shift_decay (hd : 0 < d) (r : ℤ)
    (ht : Tendsto f high (𝓝 1)) :
    Tendsto (fun z => qCover 1 z • shift S d r f z) high (𝓝 0) := by
  let term (i j : Fin d) (z : ℂ) :=
    (qCover 1 z * phase d r i (-z) * phase d r j z) •
      (proj S d r i * f z * proj S d r j)
  have eq (z : ℂ) : qCover 1 z • shift S d r f z = ∑ i, ∑ j, term i j z := by
    simp only [term,shift,twist]
    rw [Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
    simp_rw [Matrix.mul_sum,Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
  have ht' (i j : Fin d) : Tendsto (term i j) high (𝓝 0) := by
    simpa only [zero_smul] using
      (decay hd r i j).smul ((ht.const_mul (proj S d r i)).mul_const (proj S d r j))
  simp_rw [eq]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => ht' i j))

open scoped Matrix.Norms.Operator in
lemma diff_mul {g : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (fun t => f t * g t) z :=
  hf.mul hg

lemma tendsto_det {l : Filter ℂ} {M : Matrix n n ℂ}
    (ht : Tendsto f l (𝓝 M)) : Tendsto (fun z => (f z).det) l (𝓝 M.det) :=
  (continuous_id.matrix_det.tendsto M).comp ht

lemma det_eventually {l : Filter ℂ} {M : Matrix n n ℂ}
    (ht : Tendsto f l (𝓝 M)) (h : M.det = 1) :
    ∀ᶠ z in l, (f z).det ≠ 0 :=
  (tendsto_det ht).eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds
    (show M.det ≠ 0 by rw [h]; exact one_ne_zero))

lemma descend_shift (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ)
    (hper : ∀ z, f (z+1) * S = S * f z)
    (hdiff : ∀ᶠ z in high, DifferentiableAt ℂ f z)
    (ht : Tendsto f high (𝓝 1)) :
    ∃ g : ℂ → Matrix n n ℂ, AnalyticAt ℂ g 0 ∧ (g 0).det = 1 ∧
      ∀ z, g (qCover 1 z) = shift S d r f z := by
  have hper' : Function.Periodic (shift S d r f) 1 := by
    intro z
    have he : twist S d r (z+1) = S * twist S d r z := by
      rw [add_comm, twist_add hd hs, twist_one hd hs]
    have he' : twist S d r (-(z+1)) * S = twist S d r (-z) := by
      nth_rw 2 [←twist_one hd hs r]
      rw [← twist_add hd hs, show -(z+1)+1 = -z by ring]
    unfold shift
    rw [he, ←mul_assoc, mul_assoc _ (f _), hper, ←mul_assoc _ S, he']
  have hdiff' : ∀ᶠ z in high, DifferentiableAt ℂ (shift S d r f) z := by
    filter_upwards [hdiff] with z hz
    have htw := (differentiable_twist (S:=S) (d:=d) r (-z)).comp (f:=fun z => -z) z
      differentiableAt_id.neg
    exact diff_mul (diff_mul htw hz) (differentiable_twist _ _)
  obtain ⟨g, hg, he⟩ := descend _ hper' hdiff' (shift_decay hd r ht)
  refine ⟨g, hg, ?_, he⟩
  have hg' := tendsto_det (hg.continuousAt.tendsto.comp (q_tendsto (d:=1) zero_lt_one))
  have eq (z : ℂ) : (g (qCover 1 z)).det = (f z).det := by
    rw [he, shift, det_mul_comm, ←mul_assoc, twist_mul_neg hd hs, one_mul]
  simp_rw [Function.comp_apply, eq] at hg'
  have := high_neBot
  exact (tendsto_nhds_unique hg' (tendsto_det ht)).trans det_one

lemma stable_downstairs {W : Fil n} {g : ℂ → Matrix n n ℂ}
    (hg : ContinuousAt g 0)
    (hstable : ∀ᶠ z in high, ∀ p, MatStable (g (qCover 1 z)) (W p)) :
    ∀ᶠ q in 𝓝 0, ∀ p, MatStable (g q) (W p) := by
  have := high_neBot
  apply of_punctured (fun p => (closed_stabilizer _).mem_of_tendsto
    (hg.tendsto.comp (q_tendsto (d:=1) zero_lt_one))
    (hstable.mono fun _ hz => hz p))
  have h₁ : 0 < ((1 : ℕ) : ℝ) := by simp
  filter_upwards [(invQParam_tendsto h₁).eventually hstable, self_mem_nhdsWithin]
    with q hq hne
  rwa [qCover, qParam_right_inv h₁.ne' hne] at hq

end Canonical
end OAI.NumberTheory.Transcendence.IteratedPeriods
