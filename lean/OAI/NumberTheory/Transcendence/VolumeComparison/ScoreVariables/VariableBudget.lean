module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.TestBound
public import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.ScoreExponents
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Stitching
public import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Expenditure

/-!
# Budget with extra variables

* Depth enlarged: ≥ k on each new variable. Mesh 1 there.
* Full per block survives tagging at zero slope,
  pole allowance 1 on the extra (`none`) variable.
* For stitching we pay an extra offset at infinity (Bunt;
  cf. SetupProof).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds Puiseux

open Real Arith

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
    (T : Test M Y Q C J K)

local notation "Pₛ" => Pins J C

def teeth (e : J → ℕ+) : Pₛ → ℕ+ := Sum.elim e 1

def hook : Pₛ → ℤ := needle (-1) 0

theorem hook_nonneg : 0 ≤ (hook : Pₛ → ℤ) := by
  rintro (j|(_|c)) <;> simp [hook,needle]

def slack (d : Level) (N : ℝ) (c : Option C) : ℝ :=
  (4*d.R*N - c.elim 0 T.score)/d.lam

def span (d : Level) (N : ℝ) (S : J → ℝ) : Pₛ → ℝ :=
  Sum.elim S (slack T d N)

variable [NumberField K] {e : J → ℕ+} (s : GrowthBudget K e)

def cord : GrowthBudget K (teeth (C := C) e) :=
  { s.rename old (teeth e) with
    m := hook + pad old s.m
    m_nonneg := add_nonneg hook_nonneg ((pad_nonneg ..).mpr s.m_nonneg) }

def net (N : ℝ) : GrowthBudget K (teeth (C := C) e) :=
  (cord s).puff (2*N)

variable {T s}
variable [Fintype C] [Fintype J] {d : Level} {N : ℝ} {S : J → ℝ}
  (hr : T.TestBound d N S s)
include hr

theorem cord_full (q : Q) (c : C) : (cord s).Full (cloth T q c) := by
  have h (v σ) :
      Quote (teeth e) v σ ((cord s).h v σ) (cord s).m (s.b v σ) (cloth T q c) := by
    have h0 : (s.rename old (teeth (C := C) e)).Full _ :=
      (hr.full q c).rename old rfl
    have hm : 0 ≤ mark (J := J) c + hook := by
      classical
      rintro (j|(_|c')) <;> simp [mark, hook, needle, Pi.single_apply]
      split <;> simp
    have h1 : Bill (teeth e) v σ ((cord s).h v σ) hook 0 (HahnSeries.single (mark c) 1) :=
      bill_single hm (by
        simpa using one_le_exp (depth_nonneg (teeth e) ((cord s).h_nonneg v σ) hm))
    rw [← zero_add (s.b ..)]
    exact h1.smul ⟨h0.pole,h0.bulk v σ⟩
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* completedAt none))
  exact ⟨(h none σ).pole, fun v τ => (h v τ).bulk⟩

theorem seam (v σ) :
    (net (C := C) s N).b v σ =
      s.b v σ + if v = none then 2*N else 0 := by
  rw [net, GrowthBudget.puff_b, max_eq_left (by linarith [hr.one])]
  rfl

theorem board_quote [Fintype Q] [Nonempty C] (i : K →+* F) (v) (σ : F →+* completedAt v) :
    Quote (teeth e) v σ ((net s N).h v (σ.comp i)) (net s N).m
      ((net (C := C) s N).b v (σ.comp i)) (board T i) := by
  have h : (net s N).Full (stitch M Y (cloth T)) := by
    refine GrowthBudget.Full.stitch T.nonempty (cord_full hr) rfl rfl (fun τ => ?_) (fun v hv τ => ?_)
    · rw [seam hr, ite_eq_left rfl, exp_add, mul_comm, two_mul, exp_add,
        Fintype.card_prod, Nat.cast_mul]
      have hc := hr.cols.trans (le_trans (le_add_of_nonneg_right zero_le_one)
        (Real.add_one_le_exp N))
      have hq := (Nat.cast_le.mpr (Fintype.card_le_of_embedding T.pivot)).trans hc
      gcongr
      exact le_rfl
    · rw [seam hr, ite_eq_right hv, add_zero]
      exact le_rfl
  -- compare PeriodBounds.HodgeBounds.CompositeHeights.Press (descent)
  rw [board]
  refine ⟨fun a ha => h.pole a (fun hz => ha ?_),
    ⟨(h.bulk v (σ.comp i)).single,(h.bulk v (σ.comp i)).range⟩⟩
  rw [coeffM_map_up, hz, Matrix.map_zero i (map_zero _)]

omit [NumberField K] [Fintype C] [Fintype J] hr in
theorem paid_slack (c : Option C) :
    d.lam * slack T d N c = 4*d.R*N - c.elim 0 T.score :=
  mul_div_cancel₀ _ d.lam_pos.ne'

theorem long_slack (c : Option C) : d.k ≤ slack T d N c := by
  have r := d.R_pos
  refine le_of_mul_le_mul_left ?_ d.lam_pos
  rw [paid_slack]
  have hd : d.lam*d.k ≤ 2*d.R :=
    (le_div_iff₀ d.k_pos).mp (by rw [mul_div_assoc]; exact d.lam_le)
  cases c with
  | none => simp; nlinarith [hr.one]
  | some c => simp; nlinarith [hr.one,(abs_le.mp (hr.scores c)).2]

theorem deep (j) : 0 < span T d N S j := by
  rcases j with j|c
  · exact hr.depth j
  · exact d.k_pos.trans_le (long_slack hr c)

omit hr
theorem tall (W : Pₛ → ℝ) :
    (net s N).pit W = s.pit (W ∘ Sum.inl) + W (.inr none) := by
  change depth _ _ (hook + _) = _
  rw [depth_add_right, depth_pad, add_comm]
  refine congrArg (_ + ·) ?_
  simp [depth,Fintype.sum_sum_type,Fintype.sum_option,hook,needle,teeth]

include hr in
theorem tall_span :
    d.lam * (net s N).pit (span T d N S) ≤ d.R*(5*N) := by
  rw [tall]
  change d.lam * (s.pit S + slack T d N none) ≤ _
  rw [mul_add, paid_slack]
  simpa using (show _ + (4*d.R*N - 0) ≤ _ from by linear_combination hr.pit)

omit [NumberField K] in
theorem fee_ix (l : ℕ) (a : J → ℤ) (ν : C → ℤ) (h : ∑ c, ν c = l) :
    d.lam * depth (teeth e) (span T d N S) (ix l a ν) =
      d.lam * depth e S a - T.toll ν := by
  rw [ix, depth_add_right, depth_pad, mul_add, sub_eq_add_neg]
  refine congrArg (d.lam * depth e S a + ·) ?_
  simp [depth,teeth,span,needle,Fintype.sum_sum_type,Fintype.sum_option, Test.toll]
  have hl : (l:ℝ) = ∑ x, (ν x:ℝ) := by exact_mod_cast h.symm
  rw [hl, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_add, mul_neg, ← mul_assoc, paid_slack, ← mul_assoc, paid_slack]
  simp
  ring

omit [Fintype C] [Fintype J] in
theorem old_slope (s : GrowthBudget K e) (N : ℝ) (v σ) (j) :
    (net (C := C) s N).h v σ (.inl j) = s.h v σ j :=
  pad_apply old _ _

omit [Fintype C] [Fintype J] in
theorem new_slope (s : GrowthBudget K e) (N : ℝ) (v σ) (c : Option C) :
    (net s N).h v σ (.inr c) = 0 :=
  pad_right _ _

omit [Fintype C] [Fintype J] in
theorem old_m (s : GrowthBudget K e) (N : ℝ) (j) :
    (net (C := C) s N).m (.inl j) = s.m j := by
  change 0 + pad old s.m (old j) = _
  rw [zero_add, pad_apply]

include hr in
theorem favorable {A v σ} (g : s.Good S A v σ) :
    (net s N).Good (span T d N S) A v σ := by
  rintro (j|c)
  · rw [old_slope]; exact g j
  · rw [new_slope, mul_zero]
    exact div_nonneg (deep hr _).le (by norm_num)

end OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables
