module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.ArchFrame
public import OAI.NumberTheory.Langlands.LatticeModifications.Messages
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Local
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Scaled

/-!
# Displacement of a kicked message

A small real offset change acts on a smooth-row message, to high
accuracy, as a step of that smooth thermal.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Compression Real Period Matrix
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : Lab finiteKit}

/-- Message comparison for playback: first message pushed through A is
close to second message, and distortion itself is tiny. -/
structure Displaced (A : GL ι ℝ) (v w : Msg ι Unit D) (ε δ : ℝ) : Prop where
  blur : v.σ = w.σ
  smooth : v.smooth = w.smooth
  letter (i) : ‖scaled v.σ (lin A (v.m i).1 - (w.m i).1)‖ ≤ δ
  near : NearId v.σ (lin A) ε

theorem lin_near (A : GL ι ℝ) {σ : V ι} {ε a b : ℝ} (ha : 0 < a)
    (hε : 0 ≤ ε) (hb : 0 ≤ b) (hσ : ∀ i, σ i ∈ Set.Icc a b)
    (h : ‖A.val - 1‖ * b ≤ ε * a) :
    NearId σ (lin A) ε := by
  intro x
  have p : Vpos σ := fun i => ha.trans_le (hσ i).1
  have r : ‖x‖ ≤ b * ‖scaled σ x‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    have u := scaled_abs_le σ x i
    rw [abs_div, abs_of_pos (p i), div_le_iff₀' (p i)] at u
    exact u.trans (by gcongr; exact (hσ i).2)
  apply scaled_le p (by positivity)
  intro i
  rw [lin_apply, ← show (A.val - 1) *ᵥ x = A.val *ᵥ x - x by simp [sub_mulVec]]
  calc
    _ ≤ ‖A.val - 1‖ * (b * ‖scaled σ x‖) :=
      (norm_le_pi_norm _ i).trans ((linfty_opNorm_mulVec ..).trans (by gcongr))
    _ ≤ ε * ‖scaled σ x‖ * σ i := by
      rw [← mul_assoc, mul_right_comm ε]
      exact mul_le_mul_of_nonneg_right (h.trans (by gcongr; exact (hσ i).1)) (norm_nonneg _)

def band (m : Micro) : ℝ := m.bandwidth * m.lg ^ 300

def tiny (m : Micro) : ℝ := m.M ^ (-1000 : ℝ)

lemma band_pos (m : Micro) : 0 < band m := by unfold band; positivity
lemma tiny_pos (m : Micro) : 0 < tiny m := by unfold tiny; positivity

positivity_by band _ using band_pos
positivity_by tiny _ using tiny_pos

def cutoff (m : Micro) : ℝ := m.M ^ (0.301 : ℝ)

def slope (q : Gears) (x : Chip) (m : Micro) : ℝ := m.M * q.scan x m

lemma slope_pos (q : Gears) (x : Chip) (m : Micro) : 0 < slope q x m := by
  unfold slope; positivity

positivity_by slope _ _ _ using slope_pos

def ampBound (q : Gears) (x : Chip) (m : Micro) : ℝ :=
  m.lg * cutoff m / scale q x m

structure KickSettings (t : Tuner) (q : Gears) (x : Chip) (m : Micro) : Prop where
  blur : m.smoothBlur ≤ m.ordinaryBlur
  near : ampBound q x m * m.ordinaryBlur ≤ tiny m * m.smoothBlur
  off : ampBound q x m * (band m + m.pulse) ≤ tiny m * m.ordinaryBlur
  on_axis :
    ampBound q x m * band m + (t.scale m).η * m.smoothBlur ≤ tiny m * m.smoothBlur
  close : slope q x m * (t.scale m).η + exp (-(m.lg^4)) * cutoff m ≤ tiny m
  size : tiny m + cutoff m ≤ slope q x m * m.M ^ (-0.695 : ℝ)

private theorem round_step (s : Scale) (a : ℝ) : ∃ k : ℤ, |s.step k - a| ≤ s.η := by
  have h : 0 < s.η := by unfold Scale.η; positivity
  refine ⟨⌊a/s.η⌋, ?_⟩
  have l := (le_div_iff₀' h).mp (Int.floor_le (a/s.η))
  have r := (div_lt_iff₀' h).mp (Int.lt_floor_add_one (a/s.η))
  unfold Scale.step
  rw [abs_le]
  constructor <;> linarith

variable {Leg : Type} {c : ClockData Leg} {h : Chassis c}
  {t : Tuner} {q : Gears} {x : Chip} {m : Micro}

abbrev wheel (h : Chassis c) (t : Tuner) (m : Micro) (j : Fin h.g) :
    Smooth (h.Ax none) m.msgLab :=
  ⟨h.dst j, t.scale m, Prod.fst⟩

abbrev kicked (h : Chassis c) (t : Tuner) (m : Micro) (j : Fin h.g) :
    Msg (h.Ax none) Unit m.msgLab :=
  h.msg t m none (.inl j)

private theorem shape (j : Fin h.g) (i : m.msgLab) :
    ((kicked h t m j).m i).1 = t.base m _ i.2 +
      Pi.single (h.src j) (m.pulse * ((wheel h t m j).sign i : ℝ)) := by
  refine congrArg (t.base m (h.Ax none) i.2 + ·) ?_
  change (if i.1 then h.kick m none (.inl j) else -h.kick m none (.inl j)) = _
  change _ = (Pi.single (h.src j) (m.pulse * ((if i.1 then 1 else -1 : ℤ) : ℝ)) : V (h.Ax none))
  split <;> funext k <;> simp [Chassis.kick, Pi.single_apply]
  split <;> simp

private theorem scalar (r sign Δ : ℝ) :
    r * (m.pulse * sign) - sign * Δ * m.smoothBlur =
      -(sign * (Δ - m.gain * r) * m.smoothBlur) := by
  unfold Micro.gain
  field_simp
  ring

private theorem letter (cfg : KickSettings t q x m) (j : Fin h.g) (i : m.msgLab)
    {A : GL (h.Ax none) ℝ} (hb : ‖A.val - 1‖ ≤ ampBound q x m)
    (hp : ‖t.base m (h.Ax none) i.2‖ ≤ band m)
    {k : ℤ} (hk : |(t.scale m).step k -
      m.gain * (A.val - 1) (h.dst j) (h.src j)| ≤ (t.scale m).η) :
    let v := kicked h t m j
    let w := v.step (wheel h t m j) k
    ‖scaled v.σ (lin A (v.m i).1 - (w.m i).1)‖ ≤ tiny m := by
  intro v w
  let p := t.base m (h.Ax none) i.2
  let s := wheel h t m j
  let sign : ℝ := s.sign i
  let Δ := (t.scale m).step k
  let B := A.val - 1
  have sign_abs : |sign| = 1 := by unfold sign Smooth.sign; split <;> simp
  apply scaled_le (σ := v.σ) (fun a => h.blur_pos m none (.inl j) a) (tiny_pos _).le
  intro a
  change |(lin A _ - ((v.m i).1 + s.offset v.σ k i)) a| ≤ _
  rw [lin_apply, ← sub_sub, ← show B *ᵥ (v.m i).1 =
    A.val *ᵥ (v.m i).1 - (v.m i).1 by simp [B,sub_mulVec], Pi.sub_apply]
  have eq : (v.m i).1 = p + Pi.single (h.src j) (m.pulse * sign) := shape ..
  by_cases ha : a = h.dst j
  · subst a
    let a := h.dst j
    have blur : v.σ a = m.smoothBlur := ite_eq_left rfl
    have off : s.offset v.σ k i a = sign * Δ * v.σ a := ite_eq_left rfl
    rw [eq, mulVec_add, mulVec_single, Pi.add_apply, off, blur]
    change |(B *ᵥ p) a + B a (h.src j) * (m.pulse * sign) - _| ≤ _
    rw [add_sub_assoc,scalar]
    refine (abs_add_le ..).trans (le_trans ?_ cfg.on_axis)
    rw [abs_neg,abs_mul,abs_mul,sign_abs,one_mul,abs_of_pos m.smoothBlur_pos]
    exact add_le_add ((norm_le_pi_norm _ _).trans ((linfty_opNorm_mulVec B p).trans
      (mul_le_mul hb hp (norm_nonneg _) ((norm_nonneg _).trans hb))))
      (mul_le_mul_of_nonneg_right hk m.smoothBlur_pos.le)
  · have blur : v.σ a = m.ordinaryBlur := ite_eq_right ha
    have off : s.offset v.σ k i a = 0 := ite_eq_right ha
    rw [off,sub_zero,blur]
    refine (norm_le_pi_norm _ _).trans ((linfty_opNorm_mulVec B _).trans (le_trans ?_ cfg.off))
    apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
    rw [eq]
    refine (norm_add_le ..).trans ?_
    rw [Pi.norm_single,Real.norm_eq_abs,abs_mul,sign_abs,mul_one,abs_of_pos m.pulse_pos]
    exact add_le_add hp le_rfl

theorem KickSettings.displace (cfg : KickSettings t q x m) {z : Fin h.g → ℝ}
    {A : GL (h.Ax none) ℝ}
    (hf : Snug m h.dst h.src (scale q x m) z A) (hz : ‖z‖ ≤ cutoff m)
    (hp : ∀ i, ‖t.base m (h.Ax none) i‖ ≤ band m) (j : Fin h.g) :
    ∃ k : ℤ,
      Displaced A (kicked h t m j) ((kicked h t m j).step (wheel h t m j) k) (tiny m) (tiny m) ∧
      |slope q x m * (t.scale m).step k - z j| ≤ tiny m ∧
      |(t.scale m).step k| ≤ m.M ^ (-0.695 : ℝ) := by
  have hb : ‖A.val - 1‖ ≤ ampBound q x m :=
    hf.bound.trans (by unfold ampBound; gcongr)
  let a := (A.val - 1) (h.dst j) (h.src j)
  obtain ⟨k,hk⟩ := round_step (t.scale m) (m.gain * a)
  refine ⟨k, ⟨rfl,rfl,fun i => letter cfg j i hb (hp _) hk, ?_⟩, ?_⟩
  · refine lin_near _ m.smoothBlur_pos (tiny_pos _).le m.ordinaryBlur_pos.le ?_
      ((mul_le_mul_of_nonneg_right hb m.ordinaryBlur_pos.le).trans cfg.near)
    intro i
    change (if i = h.dst j then m.smoothBlur else m.ordinaryBlur) ∈ Set.Icc _ _
    split
    · exact ⟨le_rfl,cfg.blur⟩
    · exact ⟨cfg.blur,le_rfl⟩
  · have hs := slope_pos q x m
    have close : |slope q x m * (t.scale m).step k - z j| ≤ tiny m := by
      refine (abs_sub_le _ (slope q x m * (m.gain * a)) _).trans (le_trans ?_ cfg.close)
      apply add_le_add
      · rw [← mul_sub, abs_mul, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_left hk hs.le
      · rw [← mul_assoc]
        exact (hf.entry j).trans (by gcongr)
    refine ⟨close, (mul_le_mul_iff_right₀ hs).mp (le_trans ?_ cfg.size)⟩
    rw [← abs_of_pos hs, ← abs_mul]
    rw [← sub_add_cancel (slope q x m * _) (z j)]
    exact (abs_add_le ..).trans
      (add_le_add close ((norm_le_pi_norm z j).trans hz))

/-! ## Unkicked messages -/

theorem displace_quiet {v : Msg ι Unit D} {a : ℝ} (ha : 0 < a) (hσ : ∀ i, v.σ i = a)
    (hp : ∀ i, ‖(v.m i).1‖ ≤ band m) {R δ : ℝ} (hr : R ≤ tiny m) (hd : 0 ≤ δ)
    (h : R * band m ≤ δ * a)
    {A : GL ι ℝ} (hb : ‖A.val - 1‖ ≤ R) :
    Displaced A v v (tiny m) δ := by
  refine ⟨rfl,rfl,fun i => ?_, lin_near _ ha (tiny_pos _).le ha.le
    (fun j => ⟨(hσ j).ge,(hσ j).le⟩)
    (mul_le_mul_of_nonneg_right (hb.trans hr) ha.le)⟩
  apply scaled_le (σ := v.σ) (fun i => ha.trans_eq (hσ i).symm) hd
  intro j
  rw [lin_apply, hσ, ← show (A.val - 1) *ᵥ (v.m i).1 = A.val *ᵥ _ - _ by simp [sub_mulVec]]
  exact (norm_le_pi_norm _ j).trans ((linfty_opNorm_mulVec ..).trans
    ((mul_le_mul hb (hp i) (norm_nonneg _) ((norm_nonneg _).trans hb)).trans h))

def tight (q : Gears) (x : Chip) (m : Micro) : ℝ :=
  m.lg * m.M ^ (0.001 : ℝ) / scale q x m

def loose (m : Micro) : ℝ := m.lg * exp (-(m.lg ^ 7))

def detectorError (m : Micro) : ℝ := m.M ^ (-0.23 : ℝ)


structure QuietSettings (q : Gears) (x : Chip) (m : Micro) : Prop where
  tight_le : tight q x m ≤ loose m
  loose_le : loose m ≤ tiny m
  det : tight q x m * band m ≤ detectorError m * m.detBlur
  osc : loose m * band m ≤ tiny m * m.oscBlur
  ord : loose m * band m ≤ tiny m * m.ordinaryBlur
  finer : loose m * band m ≤ tiny m * m.finerBlur

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
