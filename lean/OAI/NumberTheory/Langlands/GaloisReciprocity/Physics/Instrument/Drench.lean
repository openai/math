module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gas
import OAI.NumberTheory.Langlands.Noise.Mass
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.Probability.Langlands.Cov.Topology

/-!
# Metric accuracy of profiles

Fixed levels and bounded frames and covariance points. In normalized
units the passive profile chart becomes isometric, and a pair of profiles
responds to a frame gate by opposite changes in their covariance arguments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Noise Pitch EN Probability.Langlands.Cov _root_.Filter Fwd
open scoped Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

namespace Instrument

theorem Ready.noise {d : Instrument s υ} (h : d.Ready) : Physical d.C.G :=
  ⟨h.climate.cone, .inl h.climate.hasSplit, _, h.climate.hasRate⟩

theorem Ready.temp_mul_speed {d : Instrument s υ} (h : d.Ready) :
    temp d.W * Noise.speed d.C.G K d.k = 1 := by
  rw [Noise.speed, h.climate.hasRate, one_mul]
  change (√(mass K d.k))⁻¹ * √(mass K d.k) = 1
  apply inv_mul_cancel₀
  rw [mass_linear]
  have := massUnit_pos K
  have := h.positive
  positivity

/-- Single normalized profile. -/
def splash (d : Instrument s υ) (l : ι → ℕ) (P : Point ι) :
    d.S.Flag (GroupLab d.W ι) :=
  gas d.W d.C (d.pal.profile d.C.G l P)

/-- Primary and spare profiles. -/
def drench (d : Instrument s υ) (l : ι → ℕ) (P Q : Point ι) :
    d.S.Flag (Aux d.W ι) :=
  gas d.W d.C (d.pool l P Q)

omit [DecidableEq ι] in
theorem Ready.drench {d : Instrument s υ} (h : d.Ready)
    (l : ι → ℕ) (P Q : Point ι) :
    d.drench l P Q = d.S.screen.adjoin (d.splash l P) (d.splash l Q) :=
  h.climate.gas_tens ..

theorem Ready.dist_water {d : Instrument s υ} (h : d.Ready)
    (l : ι → ℕ) (P Q : Point ι) :
    dist (d.water l P) (d.water l Q) = dist (d.splash l P) (d.splash l Q) := by
  change dist (d.drench l P 1) (d.drench l Q 1) = _
  rw [h.drench, h.drench, Screen.dist_adjoin_left]

structure Flood (d : I → Instrument s υ) (u : Filter I) : Prop where
  large : Tendsto (fun i => (d i).k) u atTop
  ready : ∀ᶠ i in u, (d i).Ready

namespace Flood

open Probability.Langlands

variable {d : I → Instrument s υ} {u : Filter I}

section
open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

private theorem small {p : I → Point ι} {P} (hp : Tendsto p u (𝓝 P)) :
    ∀ᶠ r in atTop, ∀ᶠ i in u, SmallPt r (p i) := by
  have mn {q : I → Point ι} {Q} (hq : Tendsto q u (𝓝 Q)) :
      ∀ᶠ r in atTop, ∀ᶠ i in u, ‖(q i).val‖ ≤ r :=
    (eventually_gt_atTop _).mono fun _ hr =>
      (((Point.continuous_val.tendsto Q).comp hq).norm).eventually (ge_mem_nhds hr)
  filter_upwards [mn hp, mn hp.inv] with r a b
  filter_upwards [a, b] with i x y
  exact ⟨x, y⟩

private theorem short {f : I → Frame ι} {F} (hf : Tendsto f u (𝓝 F)) :
    ∀ᶠ r in atTop, ∀ᶠ i in u, Short r (f i) := by
  have mn {g : I → Frame ι} {G} (hg : Tendsto g u (𝓝 G)) :
      ∀ᶠ r in atTop, ∀ᶠ i in u, ‖(g i).val‖ ≤ r :=
    (eventually_gt_atTop _).mono fun _ hr =>
      (((Units.continuous_val.tendsto G).comp hg).norm).eventually (ge_mem_nhds hr)
  filter_upwards [mn hf, mn hf.inv] with r a b
  filter_upwards [a, b] with i x y
  exact ⟨x, y⟩

end

variable (h : Flood d u)
include h

private theorem power {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => ((d i).k : ℝ) ^ t) u atTop :=
  (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop.comp h.large)

private theorem giant : Tendsto (fun i => bound (d i).k) u atTop :=
  Real.tendsto_exp_atTop.comp (h.power (by norm_num))

theorem window (t : ℝ) : ∀ᶠ i in u, |t| ≤ ((d i).k : ℝ) ^ (0.87 : ℝ) :=
  (h.power (t := 0.87) (by norm_num)).eventually (eventually_ge_atTop _)

theorem level (j : ℕ) : ∀ᶠ i in u, Level (d i).k j :=
  (h.power (t := 0.001) (by norm_num)).eventually (eventually_ge_atTop _)

omit [DecidableEq ι] in
theorem levels (l : ι → ℕ) : ∀ᶠ i in u, ∀ j, Level (d i).k (l j) :=
  eventually_all.mpr fun _ => h.level _

theorem tendsto_loss : Tendsto (fun i => loss (d i).k) u (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp h.large)

theorem tendsto_tiny : Tendsto (fun i => tiny (d i).k) u (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.power (by norm_num))

theorem fits {p : I → Point ι} {P} (hp : Tendsto p u (𝓝 P)) :
    ∀ᶠ i in u, Fits (d i).k (p i) := by
  obtain ⟨r,hr⟩ := (small hp).exists
  filter_upwards [hr, h.giant.eventually (eventually_ge_atTop r)] with i h₁ h₂
  exact (fits_iff ..).mpr (h₁.mono h₂)

variable [Thermal] (l : ι → ℕ)

theorem good (n : ℕ) : ∀ᶠ i in u, (d i).pal.Good n := by
  filter_upwards [h.large.eventually (eventually_good s n), h.ready] with i hi hv
  exact hi _ hv.den

theorem dist_splash {p q : I → Point ι} {P Q} (hp : Tendsto p u (𝓝 P)) (hq : Tendsto q u (𝓝 Q)) :
    Tendsto (fun i => dist ((d i).splash l (p i)) ((d i).splash l (q i))) u (𝓝 (dist P Q)) := by
  have C : Continuous (fun x : Point ι × Point ι => dist x.1 x.2) :=
    Cov.continuous_dist_comp continuous_fst continuous_snd
  have H : Tendsto (fun i => dist (p i) (q i)) u (𝓝 (dist P Q)) := by
    have htmp := (C.tendsto (P,Q)).comp (hp.prodMk_nhds hq)
    simpa only [Function.comp_def] using htmp
  have E := (h.tendsto_loss.mul H).add h.tendsto_tiny
  rw [zero_mul,zero_add] at E
  refine H.congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ E
  filter_upwards [h.good (Fintype.card ι), h.ready, h.levels l, h.fits hp, h.fits hq]
    with i hg hv hl hp' hq'
  have := mul_le_mul_of_nonneg_left (hg.dist_est hv.noise le_rfl hl hp' hq')
    (temp_nonneg (d i).W)
  rw [← abs_of_nonneg (temp_nonneg _), ← abs_mul, abs_of_nonneg (temp_nonneg _),
      mul_sub, ← mul_assoc, hv.temp_mul_speed, ← mul_assoc, hv.temp_mul_speed, one_mul,
      one_mul] at this
  rw [dist_comm, Real.dist_eq, splash, splash, hv.climate.dist_gas]
  exact this

theorem carry (P : Point ι) {f : I → Frame ι} {F} (hf : Tendsto f u (𝓝 F)) :
    Tendsto (fun i => dist
      ((d i).S.run ((d i).pal.doubleGate (f i)).port ((d i).water l P))
      ((d i).drench l (F • P) (F⁻¹ • (1 : Point ι)))) u (𝓝 0) := by
  have E := ((h.tendsto_tiny.const_mul 4).add
    (h.dist_splash l (Q := F • P) (hf.smul_const P) tendsto_const_nhds)).add
    (h.dist_splash l (Q := F⁻¹ • (1 : Point ι)) (hf.inv.smul_const 1) tendsto_const_nhds)
  rw [Point.dist_self, Point.dist_self, mul_zero, zero_add, zero_add] at E
  obtain ⟨r,hr,hf',hp,hq⟩ :=
    ((eventually_ge_atTop 4).and ((short hf).and
      ((small (tendsto_const_nhds (x := P))).and
       (small (tendsto_const_nhds (x := (1 : Point ι))))))).exists
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ E
  filter_upwards [h.good (Fintype.card ι), h.ready, h.levels l, hf', hp, hq,
    h.giant.eventually (eventually_ge_atTop (r^14))] with i hg hv hl hf' hp hq hb
  refine (dist_triangle4 _ ((d i).drench l (f i • P) ((f i)⁻¹ • (1 : Point ι)))
    ((d i).drench l (F • P) ((f i)⁻¹ • (1 : Point ι))) _).trans ?_
  gcongr
  · change dist ((d i).S.run _ (gas _ _ ((d i).pool l P 1))) _ ≤ _
    rw [← hv.climate.gas_push, drench, hv.climate.dist_gas]
    refine le_trans (mul_le_mul_of_nonneg_left
      (hg.doubleGate_est hv.noise le_rfl hl hl hr hb hp hq hf') (temp_nonneg _)) ?_
    rw [mul_left_comm, ← mul_assoc (temp _), hv.temp_mul_speed, one_mul]
  · rw [hv.drench, hv.drench, Screen.dist_adjoin_left]
  · rw [hv.drench, hv.drench, Screen.dist_adjoin_right]
    exact mul_le_of_le_one_left dist_nonneg (d i).S.screen.rank_le_one

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Instrument.Flood
