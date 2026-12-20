module
public import OAI.NumberTheory.ShaAV.Seed.Volume.Setup
public import OAI.NumberTheory.ShaAV.Torus.API

import OAI.NumberTheory.ShaAV.Torus.Division
import OAI.NumberTheory.ShaAV.Seed.SecHeight
import OAI.NumberTheory.ShaAV.Seed.Volume.Probe
import OAI.NumberTheory.ShaAV.Seed.Volume.Bound
import OAI.NumberTheory.ShaAV.Seed.Volume.Arith

/-!
# Total height of the intersection

Here we apply the determinant bound. The points where we sample sections
to form determinants are torsion, so that their height contribution is zero.
This is important for avoiding a loss proportional to the full degree.
-/

noncomputable section
namespace SAV.Volume.Data

open Finset OAI.NumberTheory.ShaFiniteness Real OAI.NumberTheory.RankCircuits.EC

variable [NNData] {X : AV} (s : Data X)

/-- Local probe error. -/
private def error (w : World) :=
  winf (log s.D) w + s.l * log (X.slack w)

/-- Upper bound on an entry in the row indexed by `x`. -/
private def row (x : X) (w : World) :=
  winf (s.H + s.r * s.H) w + s.error w -
    log (X.meter s.n (s.l + s.l * s.r) w x)

/-- Lower bound on the log absolute value of the probe at a root. -/
private def low (x : X) (w : World) :=
  -s.error w - log (X.meter s.n s.l w x)

/-- Small sections vanishing on the intersection. -/
private def vanishing : Set (X → ℂ) :=
  {g | X.SmallSec s.n (s.l + s.l * s.r) s.act s.K (s.H + s.r * s.H) g ∧
    ∀ x ∈ zeros s.f, g x = 0}

private lemma error_finite : WFinite s.error :=
  (WFinite.winf _).add (X.slack.wFinite_log.const_mul _)

private lemma error_nonneg (w : World) : 0 ≤ s.error w := by
  refine add_nonneg ?_ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (X.slack.one_le w)))
  cases w
  · exact log_nonneg s.D_one
  · exact le_rfl

private lemma error_le : asum s.error ≤ log s.D + s.l * s.U := by
  unfold error
  rw [asum_add, asum_winf, asum_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left s.slack (Nat.cast_nonneg _)) _

variable [X.Standard] [MetricKit] [X.Algebraic]

private lemma low_spec {x : X} (hx : x ∈ zeros s.f) :
    WFinite (s.low x) ∧ asum (s.low x) = s.d * X.height x - asum s.error := by
  refine ⟨s.error_finite.neg.sub (X.wFinite_log_meter _ _ (s.rat hx)), ?_⟩
  unfold low
  rw [asum_sub, asum_neg, X.asum_log_meter _ _ (s.rat hx), sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rfl

private lemma kernel (g : X → ℂ) :
    g ∈ Submodule.span ℂ s.vanishing ↔
      g ∈ X.sec s.n (s.l + s.l * s.r) ∧ ∀ z : zeros s.f, g z.val = 0 := by
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem _ h => exact ⟨h.1.mem, fun z => h.2 _ z.property⟩
    | zero => exact ⟨zero_mem _, fun _ => rfl⟩
    | add _ _ _ _ hi hj =>
      exact ⟨add_mem hi.1 hj.1, fun z => by rw [Pi.add_apply, hi.2 z, hj.2 z, add_zero]⟩
    | smul _ _ _ hi =>
      exact ⟨Submodule.smul_mem _ _ hi.1, fun z => by rw [Pi.smul_apply, hi.2 z, smul_zero]⟩
  · rintro ⟨hg, hz⟩
    have hk : s.r * s.l ≤ s.l + s.l * s.r := by rw [mul_comm]; exact Nat.le_add_left ..
    refine CI.Bound.span_kernel_sec s.ci s.hn s.hl s.sections s.tr hk s.span_B ?_
      hg (fun x hx => hz ⟨x, hx⟩)
    exact fun i _ h => ⟨(s.hf i).mul h, fun x hx => by rw [Pi.mul_apply, hx i, zero_mul]⟩

variable [TorusKit]

private lemma row_spec {x : X} (hx : IsOfFinAddOrder x) :
    WFinite (s.row x) ∧ asum (s.row x) ≤ s.H + s.r * s.H + asum s.error := by
  have hx' := X.alg_of_finOrder hx
  refine ⟨((WFinite.winf _).add s.error_finite).sub (X.wFinite_log_meter _ _ hx'), ?_⟩
  unfold row
  rw [asum_sub, asum_add, asum_winf, X.asum_log_meter _ _ hx', X.height_tors hx' hx,
    mul_zero, neg_zero, sub_zero]

private lemma upper (w : World) {g} (hg : g ∈ s.vanishing) {x} (hx : IsOfFinAddOrder x) :
    g x ∈ alg ∧ w.v (g x) ≤ exp (s.row x w) :=
  ⟨s.alg_value hg.1 (X.alg_of_finOrder hx),
    X.fee_le_exp_iff.mp ((hg.1.bound w x).trans
      (exp_le_exp.mpr (le_add_of_nonneg_right (s.error_nonneg w))))⟩

variable [CI.Theory]

private lemma multiplier [Fintype (zeros s.f)] (w : World) :
    ∃ p : X → ℂ,
      (∀ g ∈ s.B, p * g ∈ X.sec s.n (s.l + s.l * s.r)) ∧
      (∀ g ∈ s.B, ∀ x, IsOfFinAddOrder x →
        (p * g) x ∈ alg ∧ w.v ((p * g) x) ≤ exp (s.row x w)) ∧
      ∀ z : zeros s.f, p z ∈ alg ∧ exp (s.low z w) ≤ w.v (p z) := by
  haveI : Nonempty X.ι := ⟨X.lead 0⟩
  have hZ : 2 * (Fintype.card (zeros s.f) + 1) ≤ s.D := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    linarith only [s.card_le, show (1:ℝ) ≤ (zeros s.f).ncard by exact_mod_cast s.card_pos]
  obtain ⟨p, hp, ha, hu, hl⟩ := probe X (fun z : zeros s.f => z.val) s.n s.l w
    (log_le_log (by positivity) (s.coords.trans s.U_le))
    (log_le_log (by positivity) hZ) (le_refl (s.error w))
  refine ⟨p, fun _ h => X.sec_mul hp (AV.SmallSec.mem h), ?_,
    fun z => ⟨ha _ (s.rat z.property), X.exp_le_fee_iff.mp (hl z)⟩⟩
  intro g hg x hx
  have hx' := X.alg_of_finOrder hx
  refine ⟨mul_mem (ha x hx') (s.alg_value hg hx'), X.fee_le_exp_iff.mp ?_⟩
  rw [X.fee_mul, exp_add, mul_comm (exp _)]
  refine mul_le_mul (hu x) ((AV.SmallSec.bound hg w x).trans ?_)
    (X.fee_nonneg ..) (exp_pos _).le
  exact exp_le_exp.mpr (winf_mono (le_add_of_nonneg_left (zero_le_one.trans s.hH)) w)

private lemma determinant [Fintype (zeros s.f)] :
    ∑ z : zeros s.f, asum (s.low z) ≤
      s.D * (log s.D + (s.H + s.r * s.H + asum s.error)) := by
  haveI : Nonempty (zeros s.f) := s.nonempty.coe_sort
  have h0 : 0 ≤ s.H := zero_le_one.trans s.hH
  have he := asum_nonneg s.error_finite s.error_nonneg
  refine bound (X.sec s.n (s.l + s.l * s.r)) (s.dim _ _ s.hn s.hl) (by positivity)
    {x | IsOfFinAddOrder x} ?_ (fun z : zeros s.f => z.val)
    s.vanishing s.B s.kernel s.interp s.row _
    (fun _ hx => s.row_spec hx) (fun z => (s.low_spec z.property).1)
    (fun w _ hg _ hx => s.upper w hg hx) s.multiplier
  intro g hg hz
  have h := X.dense_torsion' (X.mem_sec.mp hg)
    (fun x hx => (X.geo_eq_zero ..).mpr (hz x hx))
  exact funext fun x => (X.geo_eq_zero ..).mp (congrFun h x)

public lemma height :
    (∑ x ∈ s.finite.toFinset, s.d * X.height x) ≤
      (zeros s.f).ncard * (1000 * s.U^2 * (s.H + s.l + log s.d)) := by
  letI := s.finite.fintype
  rw [sum_subtype (p := (· ∈ zeros s.f)) _ (by simp)]
  have h := s.determinant
  simp_rw [fun z : zeros s.f => (s.low_spec z.property).2] at h
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, nsmul_eq_mul, sub_le_iff_le_add] at h
  exact h.trans (total_arith s.one_le (Nat.cast_nonneg _) s.D_pos.le s.D_le
    s.hH s.hr (Nat.cast_nonneg _) (log_nonneg s.one_le_d) s.log_D s.error_le)

end SAV.Volume.Data
