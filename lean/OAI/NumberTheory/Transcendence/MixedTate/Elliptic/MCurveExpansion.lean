module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Laurent q-expansions

For functions on the upper half-plane we use Laurent expansions near infinity,
in q_N(z)=exp(2πiz/N), N a positive integer.
This generalizes Mathlib's q-expansions (power series).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane LaurentSeries Function Filter Topology

variable {N : ℕ} {f g : ℍ → ℂ} {s t : ℂ⸨X⸩}

def q (N : ℕ) (z : ℍ) : ℂ :=
  Periodic.qParam N z

def HasExpansion (N : ℕ) (f : ℍ → ℂ) (s : ℂ⸨X⸩) : Prop :=
  ∀ᶠ z in atImInfty, HasSumAt s (q N z) (f z)

def Expands (N : ℕ) (f : ℍ → ℂ) : Prop := ∃ s, HasExpansion N f s

def expansion (N : ℕ) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  Classical.epsilon (HasExpansion N f)

lemma HasExpansion.expands (hs : HasExpansion N f s) : Expands N f := ⟨_, hs⟩

lemma Expands.has (hf : Expands N f) : HasExpansion N f (expansion N f) :=
  Classical.epsilon_spec hf

lemma level_pos (N : ℕ) [NeZero N] : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)

lemma q_ne (N : ℕ) (z : ℍ) : q N z ≠ 0 := Periodic.qParam_ne_zero _

lemma q_mem (N : ℕ) [NeZero N] (z : ℍ) : q N z ∈ punctured 1 :=
  ⟨q_ne N z, norm_qParam_lt_one ..⟩

lemma q_mul_pow (N d : ℕ) [NeZero d] (z : ℍ) : q (N * d) z ^ d = q N z := by
  unfold q Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

lemma q_pow (N : ℕ) [NeZero N] (z : ℍ) : q N z ^ N = q 1 z := by
  simpa using q_mul_pow 1 N z

lemma tendsto_q (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto (level_pos N)).comp tendsto_coe_atImInfty

lemma tendsto_q_zero (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝 0) :=
  (tendsto_q N).mono_right nhdsWithin_le_nhds

lemma transfer_disk [NeZero N] {P : ℂ → ℂ → Prop}
    (h : ∀ᶠ z in atImInfty, P (q N z) (f z)) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), P x (cuspFunction N f x) := by
  have hp := level_pos N
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hp)
  filter_upwards [ht.eventually h, punctured_mem zero_lt_one] with x h' hx
  dsimp only [comp_apply] at h'
  have eq : q N (ofComplex (Periodic.invQParam N x)) = x := by
    unfold q
    rw [ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hp hx.2 hx.1)]
    exact Periodic.qParam_right_inv hp.ne' hx.1
  rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hx.1]
  rwa [eq] at h'

namespace HasExpansion

lemma atZero [NeZero N] (hs : HasExpansion N f s) : AtZero s (cuspFunction N f) :=
  transfer_disk hs

lemma unique [NeZero N] (hs : HasExpansion N f s) (ht : HasExpansion N f t) : s = t :=
  hs.atZero.unique ht.atZero

lemma eq [NeZero N] (hs : HasExpansion N f s) : expansion N f = s :=
  hs.expands.has.unique hs

lemma eventuallyEq (hs : HasExpansion N f s) (ht : HasExpansion N g s) :
    f =ᶠ[atImInfty] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma congr (hs : HasExpansion N f s) (h : f =ᶠ[atImInfty] g) : HasExpansion N g s :=
  (h.and hs).mono fun _ hz => hz.1 ▸ hz.2

lemma ofDisk [NeZero N] {p : ℂ → ℂ} (hp : AtZero s p) : HasExpansion N (p ∘ q N) s :=
  (tendsto_q N).eventually hp

lemma ofDisk_taylor [NeZero N] {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) :
    HasExpansion N (p ∘ q N) (taylorSeries 0 p) :=
  ofDisk (.taylor hp)

lemma zero : HasExpansion N 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma one : HasExpansion N 1 1 :=
  Eventually.of_forall fun _ => .one

lemma C (c : ℂ) : HasExpansion N (fun _ => c) (HahnSeries.C c) :=
  Eventually.of_forall fun _ => .C c

lemma single (i : ℤ) : HasExpansion N (fun z => q N z ^ i) (HahnSeries.single i 1) :=
  Eventually.of_forall fun z => by
    simpa using HasSumAt.single (z := q N z) i 1

lemma add (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f + g) (s + t) :=
  (Eventually.and hs ht).mono fun _ h => h.1.add h.2

lemma neg (hs : HasExpansion N f s) : HasExpansion N (-f) (-s) :=
  Eventually.mono hs fun _ h => h.neg

lemma sub (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f - g) (s - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hs.add ht.neg

lemma mul (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f * g) (s * t) :=
  (Eventually.and hs ht).mono fun z h => h.1.mul h.2 (q_ne N z)

lemma smul (c : ℂ) (hs : HasExpansion N f s) : HasExpansion N (c • f) (c • s) :=
  Eventually.mono hs fun _ h => h.smul c

lemma pow (hs : HasExpansion N f s) (n : ℕ) : HasExpansion N (f ^ n) (s ^ n) :=
  Eventually.mono hs fun z h => h.pow (q_ne N z) n

lemma expand (hs : HasExpansion N f s) (d : ℕ+) :
    HasExpansion (N * d) f (LaurentSeries.expand d s) :=
  Eventually.mono hs fun z h => by
    rw [hasSumAt_expand, q_mul_pow]; exact h

variable [NeZero N]

lemma comp_q (hs : HasExpansion N f s) : cuspFunction N f ∘ q N =ᶠ[atImInfty] f :=
  (ofDisk hs.atZero).eventuallyEq hs

lemma eventually_ne (hs : HasExpansion N f s) (hs₀ : s ≠ 0) :
    ∀ᶠ z in atImInfty, f z ≠ 0 := by
  filter_upwards [hs.comp_q, (tendsto_q N).eventually (hs.atZero.eventually_ne hs₀)]
  rintro z hz h
  exact hz ▸ h

lemma inv (hs : HasExpansion N f s) : HasExpansion N f⁻¹ s⁻¹ :=
  (ofDisk hs.atZero.inv).congr hs.comp_q.inv

lemma div (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f / g) (s / t) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hs.mul ht.inv

lemma zpow (hs : HasExpansion N f s) (n : ℤ) : HasExpansion N (f ^ n) (s ^ n) := by
  cases n with
  | ofNat n => simpa using hs.pow n
  | negSucc n => simpa using (hs.pow (n+1)).inv

lemma tendsto_iff (hs : HasExpansion N f s) {L : Filter ℂ} :
    Tendsto f atImInfty L ↔ Tendsto (cuspFunction N f) (𝓝[≠] 0) L :=
  ⟨fun h S hS => transfer_disk (P := fun _ y => y ∈ S) (h hS),
    fun h => (h.comp (tendsto_q N)).congr' hs.comp_q⟩

lemma bounded_iff (hs : HasExpansion N f s) :
    IsBoundedAtImInfty f ↔ 0 ≤ s.orderTop := by
  rw [hs.atZero.orderTop]
  constructor
  · intro h
    by_contra! hneg
    have ht := tendsto_norm_atTop_iff_cobounded.mpr
      (hs.tendsto_iff.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg))
    obtain ⟨B, hB⟩ := (Asymptotics.isBigO_one_iff ℝ).mp h
    change ∀ᶠ z in atImInfty, ‖f z‖ ≤ B at hB
    obtain ⟨_, h₁, h₂⟩ := (hB.and (ht.eventually (eventually_gt_atTop B))).exists
    exact h₂.not_ge h₁
  · intro h
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs.atZero.meromorphicAt h
    exact (hs.tendsto_iff.mpr hc).isBigO_one ℝ

lemma zero_iff (hs : HasExpansion N f s) :
    IsZeroAtImInfty f ↔ 0 < s.orderTop := by
  change Tendsto _ _ _ ↔ _
  rw [hs.tendsto_iff, hs.atZero.orderTop,
    tendsto_zero_iff_meromorphicOrderAt_pos hs.atZero.meromorphicAt]

lemma q_one : HasExpansion N (q 1) (HahnSeries.single (N : ℤ) 1) := by
  simpa [q_pow] using single (N := N) N

end HasExpansion

lemma orderTop_pow (s : ℂ⸨X⸩) (n : ℕ) : (s ^ n).orderTop = n • s.orderTop := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

private lemma order_shift (a b : WithTop ℤ) (hb : 0 < b) :
    ∃ n : ℕ, 0 ≤ a + n • b := by
  induction a with
  | top => exact ⟨0, by simp⟩
  | coe a =>
    induction b with
    | top => exact ⟨1, by simp⟩
    | coe b =>
      obtain ⟨n, hn⟩ := Archimedean.arch (-a) (WithTop.coe_pos.mp hb)
      exact ⟨n, by exact_mod_cast (neg_le_iff_add_nonneg'.mp hn)⟩

namespace Expands

lemma mul (hf : Expands N f) (hg : Expands N g) : Expands N (f * g) :=
  (hf.has.mul hg.has).expands

lemma add (hf : Expands N f) (hg : Expands N g) : Expands N (f + g) :=
  (hf.has.add hg.has).expands

lemma sub (hf : Expands N f) (hg : Expands N g) : Expands N (f - g) :=
  (hf.has.sub hg.has).expands

lemma neg (hf : Expands N f) : Expands N (-f) :=
  hf.has.neg.expands

lemma pow (hf : Expands N f) (n : ℕ) : Expands N (f ^ n) :=
  (hf.has.pow n).expands

lemma smul (hf : Expands N f) (c : ℂ) : Expands N (c • f) :=
  (hf.has.smul c).expands

lemma congr (hf : Expands N f) (h : f =ᶠ[atImInfty] g) : Expands N g :=
  (hf.has.congr h).expands

variable [NeZero N]

lemma inv (hf : Expands N f) : Expands N f⁻¹ :=
  hf.has.inv.expands

lemma div (hf : Expands N f) (hg : Expands N g) : Expands N (f / g) :=
  (hf.has.div hg.has).expands

lemma mul_pow (hf : Expands N f) (hg : Expands N g) (hg₀ : IsZeroAtImInfty g) :
    ∃ n : ℕ, IsBoundedAtImInfty (f * g ^ n) := by
  obtain ⟨n, hn⟩ := order_shift (expansion N f).orderTop _ (hg.has.zero_iff.mp hg₀)
  use n
  rwa [(hf.has.mul (hg.has.pow n)).bounded_iff, HahnSeries.orderTop_mul, orderTop_pow]

end Expands

/-- At worst exponential growth at infinity. -/
def Slow (f : ℍ → ℂ) : Prop := ∃ n : ℕ, IsBoundedAtImInfty (f * q 1 ^ n)

lemma Expands.slow [NeZero N] (hf : Expands N f) : Slow f :=
  hf.mul_pow HasExpansion.q_one.expands (tendsto_q_zero 1)

def Period (N : ℕ) (f : ℍ → ℂ) : Prop :=
  Periodic (f ∘ ofComplex) ((N : ℝ) : ℂ)

variable [NeZero N]
open scoped Manifold

lemma cusp_diff (hp : Period N f) (hd : MDiff f) :
    DifferentiableOn ℂ (cuspFunction N f) (punctured 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [← Periodic.qParam_right_inv (level_pos N).ne' hz.1]
  refine Periodic.differentiableAt_cuspFunction (level_pos N).ne' hp ?_
  exact UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨_, Periodic.im_invQParam_pos_of_norm_lt_one
    (level_pos N) hz.2 hz.1⟩)

lemma HasExpansion.hasSum (hs : HasExpansion N f s) (hp : Period N f) (hd : MDiff f)
    (z : ℍ) : HasSumAt s (q N z) (f z) := by
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs.atZero.represents (cusp_diff hp hd) (q_ne N z) (q_mem N z).2

lemma Slow.expands (hf : Slow f) (hp : Period N f) (hd : MDiff f) : Expands N f := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_one_iff ℝ).mp hn
  have h : ∀ᶠ z in atImInfty, ‖q N z‖ ^ (N * n) * ‖f z‖ ≤ C := by
    change ∀ᶠ z in atImInfty, ‖f z * q 1 z ^ n‖ ≤ C at hC
    filter_upwards [hC] with z hz
    rwa [← norm_pow, pow_mul, q_pow, mul_comm, ← norm_mul]
  obtain ⟨s, hs⟩ := exists_represents_of_moderate zero_lt_one (cusp_diff hp hd) _ _
    (transfer_disk (P := fun x y => ‖x‖ ^ (N * n) * ‖y‖ ≤ C) h)
  refine ⟨s, Eventually.of_forall fun z => ?_⟩
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs (q_ne N z) (q_mem N z).2

lemma hasExpansion_qExpansion (hp : Period N f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion N f (qExpansion N f) :=
  Eventually.of_forall fun z => (hasSumAt_coe _).mpr
    (hasSum_qExpansion (level_pos N) hp hd hb z)

lemma hasExpansion_one (hp : Period 1 f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion 1 f (qExpansion 1 f) := by
  simpa using hasExpansion_qExpansion hp hd hb

lemma HasExpansion.expand_one (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] :
    HasExpansion N f (LaurentSeries.expand ⟨N, NeZero.pos N⟩ s) := by
  simpa using hs.expand ⟨N, NeZero.pos N⟩

lemma HasExpansion.expand_coeff (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] (i : ℤ) :
    (expansion N f).coeff (N * i) = s.coeff i := by
  rw [(hs.expand_one N).eq]
  exact coeff_expand_mul ⟨N, NeZero.pos N⟩ _ _

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
