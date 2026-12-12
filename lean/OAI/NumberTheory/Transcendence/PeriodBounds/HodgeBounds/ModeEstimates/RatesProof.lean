module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Rates
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Drive
import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.RateKit


namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open VolumeComparison Puiseux
open CompositeHeights hiding Fit
open AnnularComparison Filter ModeEstimates

section
variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
  {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
  {K : Type} [Field K] [NumberField K] {φ : K →+* qbar}
  {q : ArithmeticGates t l} {D N : ℕ} {k X η : ℝ} {P : Finset (Option Nat.Primes)}
  {S : Bool → ℝ}

private lemma extract {e : ℕ+} {s : ℕ → GrowthBudget K (mesh e)}
    (hs : Tariff a t φ s N X P) :
    ∃ (w : Wage K) (W : ℕ), s = fun d => w.paid e (N*d + W) := by
  obtain ⟨W, hW⟩ := hs.pole
  let w : Wage K := {
    a := fun v σ => (s 0).h v σ false
    b := (s 0).b
    a_nonneg v σ := (s 0).h_nonneg v σ false
    b_nonneg := (s 0).b_nonneg
    a_sum := (s 0).h_summable false
    b_sum := (s 0).b_summable
    local_eq v σ τ h := ⟨congrFun (hs.same v σ τ h).2 false, (hs.same v σ τ h).1⟩
  }
  refine ⟨w, W, funext fun d => GrowthBudget.ext (hW d) (hs.b_eq d) ((hs.h_eq d).trans ?_)⟩
  funext v σ j
  cases j
  · rfl
  · exact hs.scalar v σ

private lemma letters {E : Encore t I} (h : q.HodgeEstimate E k D N X P)
    (hn : 0 < N) (hx : 1 ≤ X) : q.Letters N X P := by
  obtain ⟨P₀, hp⟩ := h.paid
  obtain ⟨H, hl⟩ := h.listen
  refine ⟨P₀, fun φ hf => ?_⟩
  obtain ⟨s, hs, hg⟩ := hp φ hf
  obtain ⟨w, W, rfl⟩ := extract hs
  obtain ⟨ζ, hz⟩ := hs.root
  exact ⟨⟨w, W, H, ζ, hz, {hs with fixed_rate := by simp}, hg, hl, hn, hx⟩, hs⟩

variable (r : q.Receipt φ N X) (hf : Fit k η S D)

include hf

omit [Digit] in
private lemma pole_width (n : ℕ) :
    ∀ᶠ i in atTop,
      N * (count k η n Nat.succ i : ℝ) ≤ ModeEstimates.tip D N * (signal k n / k) / VolumeComparison.tick i := by
  have hp := signal_pos hf.k_gt n
  have hz : 2 * N ≤ ModeEstimates.tip D N := by unfold ModeEstimates.tip; linarith
  filter_upwards [tones_step hf.k_gt hf.pos n] with i hi
  rw [le_div_iff₀' (VolumeComparison.tick_pos i), mul_left_comm]
  calc
    _ ≤ (N:ℝ) * (2 * η * (signal k n / k)) := mul_le_mul_of_nonneg_left hi.2.le (by positivity)
    _ = (2 * (N:ℝ)) * η * (signal k n / k) := by ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hf.one).trans hz)
        (div_nonneg hp.le hf.k_pos.le)

omit hf [Digit] in
private lemma base_pole (e : ℕ+) (m : ℕ) (j : Bool) :
    (pin e m j : ℝ) / (mesh e j : ℕ) ≤ m := by
  cases j
  · rw [pin_z, mesh, fuse_z, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr e.pos.ne')]
  · rw [pin_s, Int.cast_zero, zero_div]
    exact Nat.cast_nonneg _

private lemma caps (n : ℕ) :
    ∀ᶠ i in atTop, Concentration.Cap (tickLevel hf.two n i) (ModeEstimates.tip D N) X (S true) r.deposit
      (mesh q.e) S (r.sale k η n (mesh q.e) i) := by
  have hw : (r.W:ℝ) ≤ r.deposit := le_max_right _ _
  have hx : 0 ≤ X := zero_le_one.trans r.X_one
  filter_upwards [pole_width (N := N) hf n] with i hi
  exact {
    depths := hf.depths (d_tip ..)
    offset := le_max_left _ _
    slope j := (r.tariff.sum j).trans (mul_le_mul_of_nonneg_right (n_tip ..) hx)
    pole j := (base_pole q.e (N * count k η n Nat.succ i + r.W) j).trans (by
      rw [Nat.cast_add, Nat.cast_mul]
      exact add_le_add hi hw)
  }

private lemma rates [Concentration.Staff] {E : Bool → ℕ+} (hs : 0 < S true) (n : ℕ)
    (he : E = mesh q.e) :
    ∀ᶠ i in atTop, Rates hf.two n i (ModeEstimates.fee t D N) X S r.deposit (r.sale k η n E i) := by
  subst E
  have h₀ := two_le_tip D N
  have h₁ := one_le_two.trans h₀
  have hb : (Fintype.card Bool : ℝ) ≤ ModeEstimates.tip D N := by simpa
  have hx : 0 ≤ X := zero_le_one.trans r.X_one
  filter_upwards [caps r hf n, Concentration.eventually_tick_mul r.deposit hf.two n]
    with i h ha
  refine ⟨h.mono hx (tip_le ..), ?_, ?_⟩
  · refine (h.pit_le h₁ hs hb ha).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (item_le t D N (by simp [Concentration.bar, items]))
      (signal_pos hf.k_gt n).le
  · refine (h.total_le h₁ r.X_one hs (h.depths true).2 hb ha).trans ?_
    exact mul_le_mul_of_nonneg_right (item_le t D N (by simp [items])) (by positivity)

end

section

open Real

private lemma soft_aux (c : PairedAnnuli)
    {P R S k η A D : ℝ} {n : ℕ}
    (hk : 1 < k) (he : 0 < η) (he' : η ≤ 1) (hD : 0 ≤ D)
    (hz : c.S ≤ D * k) (ha : 0 ≤ A)
    (hR : A ≤ R * (η/k) * uMac k n)
    (hr : R ≤ P) (hS : S = 2 * R * (1 - log c.c'))
    (hs : S ≤ P)
    (hf : D * S / (log c.c' - log c.c) ≤ P)
    (hp : 0 ≤ P) (ht : (D+1)*R ≤ P) :
    Soft c P k η n A := by
  have hu := uMac_pos hk n
  have hk' := zero_lt_one.trans hk
  have hl : 0 ≤ 1 - log c.c' := by linarith [log_nonpos c.c'_pos.le c.right_le]
  have hsl : c.slip A ≤ S * (η/k) * uMac k n := by
    rw [hS, PairedAnnuli.slip]
    calc
      _ ≤ 2 * ((R * (η/k) * uMac k n) * (1 - log c.c')) := by gcongr
      _ = _ := by ring
  have hatch : c.allowance A ≤ P * η * uMac k n := by
    rw [PairedAnnuli.allowance]
    calc
      _ ≤ (R * (η/k) * uMac k n) * ((D+1) * k) :=
        mul_le_mul hR (by linarith) (add_nonneg zero_le_one c.S_pos.le) (ha.trans hR)
      _ = ((D+1)*R) * η * uMac k n := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨ha, hR.trans (by gcongr), hsl.trans (by gcongr), ?_, hatch, ?_⟩
  · have hpos : 0 < log c.c' - log c.c := sub_pos.mpr (log_lt_log c.c_pos c.lt_right)
    refine (c.loss_le ha).trans ?_
    calc
      _ ≤ (D*k) * (S * (η/k) * uMac k n) / (log c.c' - log c.c) :=
        div_le_div_of_nonneg_right (mul_le_mul hz hsl (c.slip_nonneg ha) (by positivity)) hpos.le
      _ = ((D * S) / (log c.c' - log c.c)) * η * uMac k n := by field_simp
      _ ≤ _ := by gcongr
  · have : uMac k n ≤ signal k n :=
      div_le_self (signal_pos hk n).le (one_le_sqrt.mpr (by norm_num))
    exact hatch.trans (mul_le_mul (mul_le_of_le_one_right hp he') this hu.le hp)

private lemma soft [Digit] {V : Chapel} {t : Tent V} {S : Bool → ℝ} {D : ℕ}
    {k η J : ℝ} (hd : Depth t S) (hf : Fit k η S D)
    (N n : ℕ) (hj : 0 ≤ J) (hl : J ≤ D) (v : t.Eye) (e : ℕ+) :
    Soft (hd.annulusPair v e) (ModeEstimates.fee t D N) k η n (ModeEstimates.rad J N k η n) := by
  have hu := uMac_pos hf.k_gt n
  have hk := hf.k_pos
  have he := hf.pos
  refine soft_aux _ (R := 8 * (D:ℝ) * (N+1)) hf.k_gt hf.pos hf.one
    (Nat.cast_nonneg _) hf.high (by unfold ModeEstimates.rad; positivity) ?_
    (item_le _ _ _ (by simp [items])) rfl ?_ ?_ (Nat.cast_nonneg _)
    (item_le _ _ _ (by simp [items]))
  · unfold ModeEstimates.rad
    gcongr
  · exact item_le _ _ _ (by simp [items, Depth.annulusPair])
  · exact item_le _ _ _ (by simp [items, Depth.annulusPair])

end

public theorem modeRates_holds [Concentration.Staff] : Stave where
  choir := choir
  staff := inferInstance
  letters := letters
  rates r hf := rates r hf
  soft := soft
  fuelDecay := fuelDecay
  fuelGrowth := fuelGrowth
  tickGrowth := tickGrowth

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
