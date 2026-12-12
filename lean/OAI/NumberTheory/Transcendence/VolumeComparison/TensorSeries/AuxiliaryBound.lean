module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.RotationCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeckInvariance
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArchProb

/-!
# Auxiliary archimedean comparison

At auxiliary positive charges tending to zero, both sets of receipts
have mean tending to zero, even after paying with no deck information
(depth costs multiplied by a fixed constant depending on the cover).
This lets us identify the two targets exactly up to degree.

Variant on the argument in *p-adic Schanuel* §8 and its formalization.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

open MeasureTheory
open scoped EmbeddingLaw OAI.Analysis.Harmonic

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}
variable {A t h : ℝ}

abbrev AirSheet (D : Sheet r.bench V t) := D.joint none D.arch

variable {z : Slip F none t} {n c : ℝ}

variable {T} in
theorem Receipt.chorus_abs [Breeze] (ha : 0 < A) (ht : t = A*d.lam)
    (good : s.Good S A none (z.1.comp i)) (rc : T.Receipt r.bench A h z c)
    (hn : 1 ≤ n) {b : J → ℕ+} (hb : ∀ j, step e b j ≤ n)
    (deck : T.Shell z h (matched S A) b) :
    |T.chorus z h (matched S A) - T.target r.bench| ≤ 4*lilt*n*c := by
  rw [abs_sub_le_iff]
  refine ⟨(sub_le_iff_le_add'.mpr (rc.chorus_upper ha ht good)).trans ?_,
    sub_le_iff_le_add'.mpr (rc.chorus_lower ha ht good hn hb deck)⟩
  exact le_mul_of_one_le_left (rc.nonneg ha) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) lilt_one) hn)

section
variable [Fintype (Roll F e)] [DecidableEq (Roll F e)]

theorem duet {D : Sheet r.bench V t} (bridge : D.Bridge)
    (ha : 0 < A) (ht : t = A*d.lam) :
    ∀ᶠ h in atTop,
      ∃ g, Fund (AirSheet D) g (42*T.spend A) ∧
        ∀ᵐ z ∂(AirSheet D), ∃ b c, g z = b + c / Fintype.card (Roll F e) ∧
          T.Receipt r.bench A h z b ∧ T.rolled.Receipt r.bench A h z c := by
  filter_upwards [T.eventually_high r ha, T.rolled.eventually_high r ha] with h hu hv
  obtain ⟨g,fg,hg⟩ := T.receipt bridge D.arch ha ht hu
  obtain ⟨k,fk,hk⟩ := T.rolled.receipt bridge D.arch ha ht hv
  have p : (0:ℝ) < Fintype.card (Roll F e) := by positivity
  refine ⟨_,(fg.add (fk.div p.le)).raise ?_,(hg.and hk).mono fun z hz => ⟨_,_,rfl,hz⟩⟩
  rw [T.rolled_spend, mul_left_comm, mul_div_cancel_left₀ _ p.ne']
  linarith

variable [Breeze]

theorem rolled_abs (ha : 0 < A) (ht : t = A*d.lam)
    (good : s.Good S A none (z.1.comp i)) (rc : T.rolled.Receipt r.bench A h z c)
    (hn : 1 ≤ n) {b : J → ℕ+} (hb : ∀ j, step e b j ≤ n)
    (deck : T.rolled.Shell z h (matched S A) b) :
    |T.chorus z h (matched S A) - T.rolled.target r.bench / Fintype.card (Roll F e)| ≤
      4*lilt*n * (c / Fintype.card (Roll F e)) := by
  have p : (0:ℝ) < Fintype.card (Roll F e) := by positivity
  rw [sub_div' p.ne', abs_div, abs_of_pos p, ← mul_div_assoc]
  rw [mul_comm _ (Fintype.card _ : ℝ), chorus, ← T.rolled_integral z h (T.matched_air_safe ha good)]
  exact div_le_div_of_nonneg_right (rc.chorus_abs ha ht good hn hb deck) p.le

attribute [local instance] archProb

theorem target_rolled (r : Roof F V) :
    T.rolled.target r.bench / Fintype.card (Roll F e) = T.target r.bench := by
  obtain ⟨n,hn,hb⟩ : ∃ n, 1 ≤ n ∧ ∀ j, step e 1 j ≤ n := by
    obtain ⟨x,hx⟩ := (Set.finite_range (step e 1)).bddAbove
    exact ⟨_,le_max_left 1 x,fun j => (hx (Set.mem_range_self j)).trans (le_max_right ..)⟩
  have k : 0 ≤ 4*lilt*n := by have := lilt_pos; positivity
  have lim : Tendsto (fun A : ℝ => A) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have tend : Tendsto (fun A => 4*lilt*n * (42*T.spend A)) (𝓝[>] 0) (𝓝 0) := by
    simpa [spend] using (((lim.mul_const (1/d.k + T.delta)).const_mul C).const_mul
      (42 : ℝ)).const_mul (4*lilt*n)
  have go : ∀ᶠ A in 𝓝[>] 0, ∀ σ, s.Good S A none σ :=
    eventually_all.mpr fun σ => eventually_all.mpr fun j =>
      (lim.mul_const _).eventually_le_const (by rw [zero_mul]; exact half_pos (T.dep j))
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin,go] with A ha good
  obtain ⟨h,g,fg,hg⟩ :=
    (T.duet (r.bridge _ (mul_pos ha d.lam_pos)) ha rfl).exists
  have f := fg.scale k
  refine le_trans ?_ f.mean
  refine le_trans (le_of_eq (by simp)) (integral_mono_ae (integrable_const
    |T.rolled.target r.bench / Fintype.card (Roll F e) - T.target r.bench|) f.integrable ?_)
  filter_upwards [hg] with z hz
  obtain ⟨b,c,eq,hb',hc⟩ := hz
  rw [eq,mul_add]
  rw [abs_sub_comm]
  refine (abs_sub_le _ (T.chorus z h (matched S A)) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]; exact hb'.chorus_abs ha rfl (good _) hn hb (T.shell_one _ _ _)
  · exact T.rolled_abs ha rfl (good _) hc hn hb (T.rolled.shell_one _ _ _)

end

/-- Large-height estimate of L¹ comparison. Only the requested
payment per sample need be integrated. -/
theorem sing [Breeze] {D : Sheet r.bench V t} (bridge : D.Bridge)
    (ha : 0 < A) (ht : t = A*d.lam) :
    ∀ᶠ h in atTop,
      ∃ g, Fund (AirSheet D) g (252*lilt*T.spend A) ∧
        ∀ᵐ z ∂(AirSheet D), s.Good S A none (z.1.comp i) →
          ((∀ j, ∃ ζ : F, IsPrimitiveRoot ζ (e j : ℕ)) ∨
            T.Shell z h (matched S A) e) →
          Fund (hue J) (fun θ => |T.air z h (matched S A) θ - T.target r.bench|) (g z) := by
  classical
  let : Fintype (Roll F e) := Fintype.ofFinite _
  have k := lilt_one
  filter_upwards [T.duet bridge ha ht] with h data
  obtain ⟨g,fg,hg⟩ := data
  refine ⟨_, (fg.scale (show 0 ≤ 6*lilt by positivity)).raise (by linarith), ?_⟩
  filter_upwards [hg] with z hz good deck
  obtain ⟨b,c,eq,hb,hc⟩ := hz
  have nb := hb.nonneg ha
  have gb : b ≤ g z :=
    (le_add_of_nonneg_right (div_nonneg (hc.nonneg ha) (by positivity))).trans eq.ge
  have hw := T.matched_air_safe ha good
  have step' (j) := (step_self e j).le
  have cost : |T.chorus z h (matched S A) - T.target r.bench| ≤ 4*lilt*1*g z := by
    rcases deck with roots|shell
    · have cp := T.rolled_abs ha ht good hc le_rfl step' (T.rolled_shell roots z h hw)
      rw [T.target_rolled r] at cp
      exact cp.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left nb).trans eq.ge) (by positivity))
    · exact (hb.chorus_abs ha ht good le_rfl step' shell).trans
        (mul_le_mul_of_nonneg_left gb (by positivity))
  have ia := T.integrable_air z h hw
  have abs_int := (ia.sub (integrable_const (T.target r.bench))).abs
  have ic := integrable_const (μ := hue J) (T.target r.bench + 2*b)
  refine ⟨.of_forall (fun _ => abs_nonneg _), abs_int, ?_⟩
  refine (integral_mono abs_int (ic.sub ia) ?_).trans ?_
  · intro θ
    simpa only [Pi.sub_apply] using (show |T.air z h (matched S A) θ - T.target r.bench| ≤
      T.target r.bench + 2*b - T.air z h (matched S A) θ from
        abs_le.mpr ⟨by linarith only [nb], by linarith only [hb.air_upper ha ht good θ]⟩)
  · rw [integral_sub' ic ia,integral_const,probReal_univ,one_smul,← chorus]
    have nz := nb.trans gb
    linear_combination (abs_le.mp cost).1 + 2*gb + 2*(g z)*k

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
