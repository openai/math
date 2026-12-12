module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Waypoints
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cost of a path approximation

The bounds on the mode counts absorb the squares of the heights and the logarithm
of the splitting bound for the cover.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Calibration Filter Topology Speed
open scoped Kronecker

variable {p : Plan}

/-- Charging for height. -/
theorem cheap_height_sq (w : Waist p) {r : ℕ → ℕ → ℝ}
    (h : p.Bounded (fun n b => p.t n b * w.S n * r n b)) :
    p.Cheap (fun n b => r n b * p.h n ^ 2) := by
  obtain ⟨a,ha,h⟩ := h.witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  have hs := w.S_pos n
  have hh := p.h_pos n
  calc
    _ = (p.t n b * w.S n * r n b) * (p.h n ^ 2 / w.S n) := by field_simp
    _ ≤ a * (p.h n ^ 2 / w.S n) := by gcongr
    _ = a * p.h n ^ 3 / (w.S n * p.h n) := by field_simp
    _ ≤ _ := by
      have : 0 < a := zero_lt_one.trans_le ha
      gcongr
      · exact p.K_pos n
      · exact (w.K_lt n).le

theorem log_budget (p : Plan) (c : ℝ) :
    ∀ᶠ n in p.U, c * Real.log (p.K n) ≤ p.h n := by
  have t : Tendsto (fun n => Real.log (p.K n) / p.h n) p.U (𝓝 0) :=
    (isLittleO_log_rpow_atTop p.a_pos).tendsto_div_nhds_zero.comp p.K_grows
  have s := t.const_mul c
  rw [mul_zero] at s
  filter_upwards [s.eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact (div_le_one (p.h_pos n)).mp (by rwa [mul_div_assoc])

theorem BandFits.log {B} (h : BandFits p B) (d : ℕ) :
    ∀ᶠ n in p.U, ∀ g : ℕ, g ≤ (2 ^ B n) ^ d → Real.log g ≤ p.h n := by
  obtain ⟨c,h⟩ := h
  filter_upwards [h, log_budget p (d * (c * Real.log 2))] with n hn tn
  intro g hg
  rcases g.eq_zero_or_pos with e | e
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact (p.h_pos n).le
  apply (Real.log_le_log (by exact_mod_cast e)
    (show (g : ℝ) ≤ (2 ^ B n) ^ d by exact_mod_cast hg)).trans
  rw [Real.log_pow, Real.log_pow]
  apply le_trans _ tn
  rw [mul_assoc (d:ℝ), mul_right_comm c]
  gcongr

namespace Job

variable {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable (j : Job f P ι d)

theorem countD :
    p.Bounded (fun n b => p.t n b * j.w.S n * (j.D n b : ℝ)) := by
  refine ⟨j.η + 1, ?_⟩
  filter_upwards [(H_ratio_grows p).eventually (eventually_ge_atTop 1)] with n hn
  filter_upwards [(j.modes n).eventually (ge_mem_nhds (lt_add_one j.η))] with b hb
  rw [mul_right_comm]
  apply le_trans _ hb
  have := p.t_pos n b
  gcongr
  exact (j.w.S_lt n).le.trans ((one_le_div (p.K_pos n)).mp hn)

theorem countM :
    p.Bounded (fun n b => p.t n b * j.w.S n * j.M n b) := by
  refine ⟨4 * j.precision + 1, .of_forall fun n => ?_⟩
  have t := (j.degree_lim n).mul_const (j.w.S n)
  rw [div_mul_cancel₀ _ (j.w.S_pos n).ne'] at t
  filter_upwards [t.eventually (ge_mem_nhds (lt_add_one _))] with b hb
  rwa [mul_right_comm]

def cost (c c' : ℝ) (n b : ℕ) :=
  (c' + c * ((j.D n b : ℝ) + j.M n b)) * p.h n ^ 2

theorem cheap_cost {c : ℝ} (hc : 0 ≤ c) (c' : ℕ → ℝ) :
    p.Cheap (fun n b => j.cost c (c' n) n b) := by
  simp only [cost, add_mul, mul_assoc c]
  refine (Plan.Cheap.constCloud _).add (Plan.Cheap.const_mul ?_ hc)
  exact (cheap_height_sq j.w j.countD).add (cheap_height_sq j.w j.countM)

theorem height (m : Port P ι) :
    ∀ᶠ n in p.U, (m.post (j.Y n)).HasHeight (p.μ n) (p.h n) := by
  filter_upwards [j.seed.height, p.h_grows.eventually m.height] with _ h g using g _ _ h

theorem afford_travel [HasMarkedCover] (kit : Meromorphic.HeightEstimates.{0}) (m o : Port P ι) (i : ι) :
    Affordable j.w j.rack (j.op (.travel m o i)) := by
  obtain ⟨c,hc,h⟩ := kit.height P.line
  choose c' hc' pay using fun n => h _ (cover_deg_pos P d (j.B n))
  refine ⟨j.M, _, j.countM, j.cheap_cost (zero_le_one.trans hc) c', ?_⟩
  filter_upwards [j.height m,j.height o,j.band.log (Nat.card (W d)^2),
    p.h_grows.eventually (eventually_ge_atTop 3)] with n hm ho G H
  obtain ⟨g,hg,g_le⟩ := (sound_marker P d (j.B n)).budget
  refine Eventually.of_forall fun b => ?_
  refine (pay n g hg _ _ _
    (markedTip d (j.B n) (Calibration.Site b) i (m.post (j.Y n)))
    (markedTip d (j.B n) (Calibration.Site b) i (o.post (j.Y n)))
    (hm _).1 (hm _).2 (ho _).1 (ho _).2 _ _).mono le_rfl ?_
  have : 0 < c := zero_lt_one.trans_le hc
  have := hc' n
  exact mul_le_mul_of_nonneg_left (by nlinarith only [H, G g g_le]) (by positivity)

open MatrixHeight

theorem free_perm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (μ : Places.Law) (e : Equiv.Perm β) :
    MeanPolyBound μ 0 0 ((1 : Matrix α α (Polynomial ℂ)) ⊗ₖ e.pmat _) := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr]
  exact MeanPolyBound.permMatrix _

variable [HasMarkedCover]

theorem afford (kit : Meromorphic.HeightEstimates.{0}) (e : Leg (Port P ι) d ι) :
    Affordable j.w j.rack (j.op e) := by
  cases e with
  | travel => exact j.afford_travel kit ..
  | pull => exact .free (fun _ _ => free_perm _ _)
  | reflect => exact .free (fun _ _ => free_perm _ _)

theorem usable (kit : Meromorphic.HeightEstimates.{0}) (l) :
    Pairing.Usable j.w (doubleRack d ι j.B j.D) (j.program l) :=
  Affordable.usable_blockDilation (Affordable.prod l fun e _ => j.afford kit e)

end Job
end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
