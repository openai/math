module

public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Rank independence of disjoint chamber levels

For a normalized meter, two dial flags on disjoint bits have jointly
Gaussian apartment scores and covariance zero. Hence their levels have
multiplicative intersection ranks. Transporting by a common gate gives
this also for chamber flags on disjoint bits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Meter
open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory MeasureTheory Filter Set

variable {X : Type*} [Flags X] (m : Meter X)

section
variable {S : Set X} {μ : Measure (X → ℝ)}
  (law : ScoreLaw S μ) (hs : ∀ a, m.dial a ∈ S)
include law hs

private lemma ae_dial_smul (r : ℝ) (a) :
    ∀ᵐ w ∂μ, w (m.dial (r • a)) = r * w (m.dial a) := by
  rcases le_total 0 r with h|h
  · rw [m.dial_smul h]; exact law.ae_dil (hs _) h
  · have e := law.ae_cadd (hs (r • a)) (hs ((-r) • a))
    have hn : 0 ≤ -r := by simpa using h
    rw [← m.dial_add, ← add_smul, add_neg_cancel, zero_smul, m.dial_zero, m.dial_smul hn] at e
    filter_upwards [e, law.ae_dil (hs a) hn, law.ae_zero] with w h k z
    linarith

private lemma dial_gauss (hr : rate X = 1) (a b) :
    HasGaussianLaw (fun w => (w (m.dial a), w (m.dial b))) μ := by
  refine ⟨by fun_prop, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  let r := L (1,0)
  let s := L (0,1)
  have e (x y : ℝ) : L (x,y) = r * x + s * y := by
    rw [show (x,y) = x • ((1,0) : ℝ × ℝ) + y • ((0,1) : ℝ × ℝ) from by ext <;> simp,
      map_add, map_smul, map_smul, mul_comm r, mul_comm s]
    rfl
  have eq : (L ∘ (fun w => (w (m.dial a), w (m.dial b)))) =ᵐ[μ]
      (fun w => w (m.dial (r • a + s • b))) := by
    filter_upwards [law.ae_cadd (hs (r • a)) (hs (s • b)), m.ae_dial_smul law hs r a,
      m.ae_dial_smul law hs s b] with w h ha hb
    rw [Function.comp_apply, m.dial_add, h, ha, hb, e]
  rw [Measure.map_congr eq, law.map_eval (hs _), m.dial_law, hr, ENNReal.ofReal_one,
    one_smul, one_smul]
  exact ⟨_, _, rfl⟩

private lemma dial_indep (hr : rate X = 1) {a b : Vec} (h : Disjoint a.support b.support) :
    IndepFun (fun w => w (m.dial a)) (fun w => w (m.dial b)) μ := by
  apply (m.dial_gauss law hs hr a b).indepFun_of_covariance_eq_zero
  simp only [covariance, law.integral (hs _), len_dial, mul_zero, sub_zero,
    law.integral_mul (hs a) (hs b), m.pair_dial_of_disjoint h]

end

lemma len_inf_dial (hr : rate X = 1) {a b : Vec} (h : Disjoint a.support b.support)
    (s t : ℝ) : len (cut (m.dial a) s ⊓ cut (m.dial b) t)
      = len (cut (m.dial a) s) * len (cut (m.dial b) t) := by
  obtain ⟨S, inc, hs⟩ := m.flat_dial.exists_max
  obtain ⟨μ, law⟩ := hs.scores
  have mem (c) := inc (mem_range_self c)
  have ha := hs.cut_mem (mem a) s
  have hb := hs.cut_mem (mem b) t
  have rank {u} (hu : ind u ∈ S) : len u = μ.real (seen u) := by rw [law.measure_seen hu, one_mul]
  rw [rank (hs.patch.inf_mem ha hb), rank ha, rank hb,
    measureReal_congr (law.seen_inf ha hb)]
  let ea := law.seen_cut (mem a) s
  let eb := law.seen_cut (mem b) t
  rw [measureReal_congr (ea.inter eb), measureReal_congr ea, measureReal_congr eb]
  have hi := (m.dial_indep law mem hr h).measure_inter_preimage_eq_mul
    (Ici s) (Ici t) measurableSet_Ici measurableSet_Ici
  exact (congrArg ENNReal.toReal hi).trans ENNReal.toReal_mul

variable {I J : Set ℕ}

lemma len_inf_eval (hr : rate X = 1) {a b : Chamber} (ha : a.On I) (hb : b.On J)
    (d : Disjoint I J) (s t : ℝ) :
    len (cut (m.eval a) s ⊓ cut (m.eval b) t) =
      len (cut (m.eval a) s) * len (cut (m.eval b) t) := by
  rw [← m.eval_combine_left ha hb d, ← m.eval_combine_right ha hb d,
    cut_gateAct, cut_gateAct, ← OrderIso.map_inf, RIso.len_eq, RIso.len_eq, RIso.len_eq]
  exact m.len_inf_dial hr (Finset.disjoint_coe.mp (d.mono ha.support hb.support)) s t

lemma Ch.len_inf {m : Meter X} {x y : X} (hx : m.Ch I x) (hy : m.Ch J y)
    (hr : rate X = 1) (d : Disjoint I J) (s t : ℝ) :
    len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t) := by
  obtain ⟨_,ha,rfl⟩ := hx
  obtain ⟨_,hb,rfl⟩ := hy
  exact m.len_inf_eval hr ha hb d s t

end OAI.NumberTheory.ShaFiniteness.Meter
