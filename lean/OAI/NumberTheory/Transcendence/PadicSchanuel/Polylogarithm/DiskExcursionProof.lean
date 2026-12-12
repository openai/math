module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.DiskExcursions
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.LocalTransportStability
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.FlagHeightBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.HarmonicEstimates
import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Stopping

/-!
# Construction of controlled polylogarithmic disks

Start from a cylinder disk and cut it twice by subharmonic potentials. The
first cut avoids zeros of the sheet factors. The second controls the continued
moments after lifting the sheet logarithms. Stability gives a common finite
family of return labels near the endpoint markings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open Filter Metric OAI.NumberTheory.Transcendence.Schanuel DiskReturn
open Real (exp)

local notation "D" => closedBall (0 : ℂ) 1
local notation "τ" => tatePeriod

namespace Shape

variable (s : Shape)

structure BoundedLogDisk (c : s.Code) (H K : ℝ) (ℓ : ℂ → s.Q → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ ℓ D
  size : ∀ z ∈ D, ‖ℓ z‖ ≤ K * H
  anchor : s.Anchorage c H (ℓ 0)

def monomialFactor (a : s.Q →₀ ℕ) (v : s.Q → ℂ) := 1 - spin (dot a v)

def AwayFromZeros (c : s.Code) (J : ℝ) (v : s.Q → ℂ) : Prop :=
  ∀ a : s.support c, exp (-(J^3)) ≤ ‖s.monomialFactor a v‖

def Initialized (c : s.Code) {N : ℕ} (v : s.Q → ℂ) (V : s.SheetLogFamily N) : Prop :=
  ∀ a ∈ s.support c, V a = principalSheetLog (dot a v)

variable {s} {c : s.Code} {H J K : ℝ} {E : ℕ} {a : s.Q →₀ ℕ} {ℓ : ℂ → s.Q → ℂ}

lemma BoundedLogDisk.comp (h : s.BoundedLogDisk c H K ℓ) {g} (hg : AnalyticOnNhd ℂ g D)
    (h0 : g 0 = 0) (hm : Set.MapsTo g D D) :
    s.BoundedLogDisk c H K (ℓ ∘ g) :=
  ⟨h.ana.comp hg hm, fun _ hz => h.size _ (hm hz), by simpa [h0] using h.anchor⟩

namespace Budget

variable (b : s.Budget c H J K E)
include b

lemma cut_cost_lt_one : 6/J < 1 :=
  (div_lt_one b.pos_J).mpr (by linarith only [b.big])

variable (h : s.BoundedLogDisk c H K ℓ)
include h

lemma monomialFactor_lo (ha : a ∈ s.support c) : exp (-J) ≤ ‖s.monomialFactor a (ℓ 0)‖ :=
  calc
    _ ≤ 1/4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith only [b.big, Real.add_one_le_exp J]
    _ ≤ ‖(1:ℂ)‖ - ‖spin (dot a (ℓ 0))‖ := by
      rw [norm_one]
      linarith only [h.anchor.letters a ha]
    _ ≤ _ := norm_sub_norm_le ..

lemma monomialFactor_hi (ha : a ∈ s.support c) (z) (hz : z ∈ D) :
    ‖s.monomialFactor a (ℓ z)‖ ≤ exp J := by
  have hs : ‖spin (dot a (ℓ z))‖ ≤ exp (J/2) := by
    rw [spin, Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ((norm_tau_mul _).trans ?_)
    linarith only [b.dot_cost (h.size z hz) ha, b.big]
  have hj : 2 ≤ exp (J/2) := by
    linarith only [b.big, Real.add_one_le_exp (J/2)]
  calc
    _ ≤ 1 + exp (J/2) := (norm_sub_le ..).trans (add_le_add norm_one.le hs)
    _ ≤ 2 * exp (J/2) := by linarith only [hj]
    _ ≤ exp (J/2) * exp (J/2) := mul_le_mul_of_nonneg_right hj (by positivity)
    _ = _ := by rw [← Real.exp_add, add_halves]

lemma cut_away_from_zeros : HarmonicEstimates.HasCutPotential (6/J) (fun z => s.AwayFromZeros c J (ℓ z)) := by
  have hj := b.pos_J
  unfold AwayFromZeros
  refine (HarmonicEstimates.exists_cut_forall (e := 2*J/J^3) ?_).mono ?_
  · intro a
    exact HarmonicEstimates.cut_away_from_zeros hj.le (by positivity)
      (fun z hz => analyticAt_const.sub (spin_ana_comp (dot_ana _ (h.ana z hz))))
      (b.monomialFactor_lo h a.prop) (b.monomialFactor_hi h a.prop)
  · rw [Fintype.card_coe]
    calc
      _ ≤ J * (2*J/J^3) := mul_le_mul_of_nonneg_right b.cap.size (by positivity)
      _ = 2/J := by field_simp
      _ ≤ _ := by gcongr; norm_num

variable {N : ℕ} [NeZero N]
variable (hd : ∀ z ∈ D, s.AwayFromZeros c J (ℓ z))
include hd

lemma exists_sheet_logs (hn : J ≤ N) :
    ∃ W : ℂ → s.SheetLogFamily N, s.AnalyticSheetTransport c ℓ W ∧ s.Initialized c (ℓ 0) (W 0) := by
  have hh (a) (ha : a ∈ s.support c) (j : ZMod N) :=
    liftLog (f := fun t => sheetFactor (dot a (ℓ t)) j)
      (fun z hz => (sheetFactor_ana _ _).comp_of_eq (dot_ana _ (h.ana z hz)) rfl)
      (fun z hz => sheetFactor_ne (norm_pos_iff.mp
        ((Real.exp_pos _).trans_le (hd z hz ⟨a,ha⟩))) j)
      (spin_principalSheetLog (h.anchor.upper a ha) j)
  choose! u hu u0 ue using hh
  refine ⟨fun t a j => u a j t / τ,
    ⟨h.ana, fun a ha j z hz => (hu a ha j z hz).div_const, ?_, ?_⟩, ?_⟩
  · intro a ha j z hz
    filter_upwards [ue a ha j z hz] with t ht
    rw [spin, mul_div_cancel₀ _ tatePeriod_ne_zero]
    exact ht
  · intro a ha z hz
    refine (b.dot_cost (h.size z hz) ha).trans_lt ?_
    linarith only [hn, b.pos_J]
  · intro a ha
    funext j
    dsimp only
    rw [u0 a ha j, mul_div_cancel_left₀ _ tatePeriod_ne_zero]

variable {W : ℂ → s.SheetLogFamily N}

lemma cut_moment_bound (r : s.AnalyticSheetTransport c ℓ W) (hi : s.Initialized c (ℓ 0) (W 0))
    (ha : a ∈ s.support c) (k : ℕ) (hk : k < s.R) :
    HarmonicEstimates.HasCutPotential (6/J^4) (fun z => ‖s.continuedMoments (ℓ z) (W z) a k‖ ≤ J^(s.R+6)) := by
  let u z := ∑ j, W z a j
  have hu : AnalyticOnNhd ℂ u D := fun z hz =>
    Finset.analyticAt_fun_sum _ fun j _ => r.sheetAna a ha j z hz
  have hj := b.one_J
  have hp := b.pos_J
  have h3 : J ≤ J^3 := le_self_pow₀ hj (by decide)
  have e : 6/J^4 = 6*(J^(s.R+1)*J^3)^2 / (J^(s.R+6))^2 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e]
  refine HarmonicEstimates.cut_norm_le_of_deriv_le (L := fun z => τ * u z) (by positivity) (by positivity)
    (by positivity) (r.continuedMoments_ana ha k) (analyticOnNhd_const.mul hu) ?_ ?_ ?_
  · rw [continuedMoments, hi a ha, continueMoment_principalSheetLog N (h.anchor.upper a ha)
      (r.slack a ha _ (by simp))]
    exact (b.standardMoments_cost h.anchor a ha k hk).trans
      (le_mul_of_one_le_right (by positivity) (hj.trans h3))
  · intro z hz
    have he : Complex.exp (τ * u z) = s.monomialFactor a (ℓ z) :=
      spin_sum_sheet fun j => r.spin_eq ha j hz
    rw [abs_le, ← Real.exp_le_exp, ← Real.exp_le_exp (x := (τ * u z).re),
      ← Complex.norm_exp, he]
    exact ⟨hd z hz ⟨a,ha⟩, (b.monomialFactor_hi h ha z hz).trans (Real.exp_le_exp.mpr h3)⟩
  · intro z hz
    rw [(r.continuedMoments_deriv ha hz k).deriv, norm_mul, norm_pow, norm_neg, norm_neg,
      ((hu z hz).differentiableAt.hasDerivAt.const_mul τ).deriv, norm_mul, mul_comm]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · have : ‖dot a (ℓ z)‖ ≤ J := (b.dot_cost (h.size z hz) ha).trans (by linarith only [hj])
      exact (pow_le_pow_left₀ (norm_nonneg _) this _).trans (pow_le_pow_right₀ hj (by omega))
    · exact le_mul_of_one_le_left (norm_nonneg _) one_le_norm_tau

lemma cut_all_moment_bounds (r : s.AnalyticSheetTransport c ℓ W) (hi : s.Initialized c (ℓ 0) (W 0)) :
    HarmonicEstimates.HasCutPotential (6/J) (fun z => ∀ j : ↥(s.support c) × Fin s.R,
      ‖s.continuedMoments (ℓ z) (W z) j.1 j.2‖ ≤ J^(s.R+6)) := by
  refine (HarmonicEstimates.exists_cut_forall (e := 6/J^4) fun j =>
    b.cut_moment_bound h hd r hi j.1.prop _ j.2.isLt).mono ?_
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul]
  have hp := b.pos_J
  calc
    _ ≤ J*J*(6/J^4) := by
      gcongr
      · exact b.cap.size
      · exact b.r
    _ = 6/J^2 := by field_simp
    _ ≤ _ := by
      gcongr
      exact le_self_pow₀ b.one_J (by decide)

omit hd

lemma exists_controlled_return_disk {x t : ℂ} {ε : ℝ} {f : ℂ → ℂ} (w : StoppingDisks)
    (hf : Returns 0 H K ε x t f) (hn : J ≤ N) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ Set.MapsTo g D D ∧
      Returns 0 H K (ε + 6/J + 6/J) x t (f ∘ g) ∧
      ∃ W : ℂ → s.SheetLogFamily N, s.AnalyticSheetTransport c (ℓ ∘ g) W ∧
        s.Initialized c (ℓ (g 0)) (W 0) ∧
        ∀ z ∈ D, s.GradedGLBounds H E (s.flagOfMoments c (ℓ (g z)) (s.continuedMoments (ℓ (g z)) (W z))) := by
  obtain ⟨g,ga,g0,gm,gd,gr⟩ := (b.cut_away_from_zeros h).cut w b.cut_cost_lt_one hf
  have h' := h.comp ga g0 gm
  obtain ⟨W,r,hi⟩ := b.exists_sheet_logs h' gd hn
  obtain ⟨q,qa,q0,qm,qb,qr⟩ := (b.cut_all_moment_bounds h' gd r hi).cut w b.cut_cost_lt_one gr
  refine ⟨g ∘ q, by simp [q0, g0], gm.comp qm, qr, W ∘ q, r.comp qa qm,
    by simpa [q0] using hi, ?_⟩
  exact fun z hz => b.trims (h.size _ (gm (qm hz)))
    (fun a ha k hk => qb z hz (⟨a,ha⟩, ⟨k,hk⟩))

end Budget

/-- Cylinder supply at this height and error. -/
def CylinderExistence (H K ε : ℝ) : Prop :=
  ∀ x t : ℂ, ‖x‖ ≤ H → ‖t‖ ≤ exp H →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f D ∧ f 0 = x ∧ (∀ z ∈ D, ‖f z‖ ≤ K * H) ∧
      Returns 0 H K ε (Complex.exp x) t (Complex.exp ∘ f)

namespace Budget

variable (b : s.Budget c H J K E)
variable {ε : ℝ} {x y : s.Q → ℂ} {i : s.Q} {z : ℂ}
include b

lemma start (hx : s.AdmissibleEndpoint c H x) (hy : s.AdmissibleEndpoint c H y)
    (hz : dist z (spin (y i)) ≤ exp (-2*H)) (supply : CylinderExistence H K ε) :
    ∃ ℓ : ℂ → s.Q → ℂ, s.BoundedLogDisk c H K ℓ ∧ ℓ 0 = coordinateLog i y z ∧
      (∀ t, EqOutside i (ℓ t) y) ∧
      Returns 0 H K ε z (spin (x i)) (fun t => spin (ℓ t i)) := by
  obtain ⟨ha,hs⟩ := b.center hy hz
  have hq : H/4 ≤ H := by linarith only [b.pos_H]
  obtain ⟨f,fa,f0,fb,fr⟩ := supply _ _ ((ha.lin i).trans hq)
    (((hx.anchorage b.pos_H.le).spin_upper i).trans (Real.exp_le_exp.mpr hq))
  let ℓ (t : ℂ) (j : s.Q) := if j = i then f t / τ else y j
  have l0 : ℓ 0 = coordinateLog i y z := by
    funext j
    by_cases h : j = i
    · subst j; simp [ℓ, f0]
    rw [coordinateLog_still h]; exact ite_eq_right h
  refine ⟨ℓ, ⟨?_, ?_, by rwa [l0]⟩, l0, fun _ _ h => ite_eq_right h, ?_⟩
  · intro t ht
    refine analyticAt_pi_iff.mpr fun j => ?_
    by_cases h : j = i
    · simp only [ite_eq_left h]
      exact (fa t ht).div_const
    · simp only [ite_eq_right h]
      exact analyticAt_const
  · intro t ht
    refine (pi_norm_le_iff_of_nonneg (b.pos_H.le.trans b.h_room)).mpr fun j => ?_
    unfold ℓ
    split
    · exact (norm_div_tau _).trans (fb t ht)
    · exact (hy.size j).trans ((div_le_self b.pos_H.le (by norm_num)).trans b.h_room)
  · unfold spin at hs
    rw [hs] at fr
    simpa [spin, ℓ, mul_div_cancel₀ _ tatePeriod_ne_zero, Function.comp_def] using fr

lemma menu (w : StoppingDisks) (supply : CylinderExistence H K (ε/2))
    (htoll : ε/2 + 6/J + 6/J ≤ ε)
    (hx : s.AdmissibleEndpoint c H x) (hy : s.AdmissibleEndpoint c H y) (hxy : EqOutside i x y)
    {N : ℕ} [NeZero N] (hn : H^E ≤ (N:ℝ)) :
    ∃ m : Finset (s.Label c i N), ReturnLabels ε H E m x y := by
  apply HorizontalDisc.exists_finite_menu b.pos_H (b.pier hx i) (b.pier hy i) hxy
  intro z hz hsep
  obtain ⟨ℓ,h,h0,hst,hr⟩ := b.start hx hy hz supply
  obtain ⟨g,g0,_,gr,W,r,hi,htr⟩ := b.exists_controlled_return_disk h w hr (b.enough.trans hn)
  refine ⟨ℓ ∘ g, W, r, htr, fun _ _ => hst _, by simpa [g0] using h0,
    hi, ?_, (HarmonicEstimates.measure_bad_boundary_le gr).trans htoll⟩
  intro t ht
  refine lt_of_lt_of_le (lt_min ?_ ?_) (gr.avoid t ht)
  · exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith only [b.pos_H])) hsep
  · exact Real.exp_lt_exp.mpr (by linarith only [b.pos_H])

end Budget

end Shape

public theorem MarkedDisk.of_estimates : MarkedDisk := by
  have w := StoppingDisks.of_estimates
  intro s C
  obtain ⟨E,hE⟩ := s.budgets C
  refine ⟨E, ?_⟩
  intro ε he
  obtain ⟨K,hK,hs⟩ := CylinderReturns.of_estimates w (ε/2) (half_pos he)
  filter_upwards [hE K hK, eventually_ge_atTop (24/ε)] with H hb high
  constructor
  · intro c x hc hx
    have b := hb c hc
    exact b.trims_flag (hx.anchorage b.pos_H.le)
  · intro c i N _ x y hn hc hx hy hxy
    have b := hb c hc
    refine b.menu w (hs H b.one_H) ?_ hx hy hxy hn
    have h := (div_le_iff₀ he).mp (high.trans b.hj)
    have h' : 6/(H^(C+2)) ≤ ε/4 := by
      rw [div_le_iff₀ b.pos_J]
      linarith only [h]
    linarith only [h']

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
