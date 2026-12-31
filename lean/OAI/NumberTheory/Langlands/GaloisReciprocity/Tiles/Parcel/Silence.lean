module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross.Portage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Detached
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mild
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.MildOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Coupon
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound.HalfPair

/-!
# Auxiliary passage test for detachment

Suppose a low program, after specializing, can also be
realized from a mixture of high programs. Its pairing with a sign
half must vanish. Using mild tails, clip an arbitrary tame test on
a separate factor. Its pairing is bounded by that of the sign half.
So we obtain detachment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse


variable [Scope] [Clock]

/-- Pay an arbitrary negligible error even multiplied by a wide range. -/
private lemma slowly {e : ∀ [Tick], ℝ} (z : ink e = 0) :
    ∃ r : ∀ [Tick], ℝ, Wide r ∧ ink (2*r*e) = 0 := by
  rcases eq_or_ne (glim e) 0 with h|h
  · exact ⟨cap,wide_cap,ink_eq_zero.mpr (by rw [glim_mul,h,mul_zero]; exact negligible_zero)⟩
  let u : ∀ [Tick], ℝ := |e|⁻¹
  have big : Wide u := by
    refine ⟨?_,?_⟩
    · unfold u; rw [glim_inv, glim_abs]; exact inv_pos.mpr (abs_pos.mpr h)
    unfold u; rw [glim_inv, glim_abs]
    exact not_moderate.mp ((negligible_iff (abs_ne_zero.mpr h)).mp (ink_eq_zero.mp z).abs)
  refine ⟨Real.sqrt u,big.root,?_⟩
  rw [ink_eq_zero]
  refine ((limited_ofNat 2).moderate.mul_negligible big.root.invNegl).mono (leO_of_abs_le ?_)
  have p : 0 < glim |e| := by rw [glim_abs]; exact abs_pos.mpr h
  pulse [p] with p
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt u)]
  refine le_trans ?_ (le_abs_self _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have q : 0 < u := inv_pos.mpr p
  rw [← one_div, le_div_iff₀' (Real.sqrt_pos.mpr q), ← mul_assoc, Real.mul_self_sqrt q.le]
  exact (inv_mul_cancel₀ p.ne').le

namespace Cross

variable {M : Mission} {L : ∀ [Tick], Stage M} {b c : ∀ [Tick], Band}
  {A : ∀ [Tick], Alphabet} {z : ∀ [Tick], (L.slot .low b).Flag A}

private lemma det (hw : Often L.toMill.Works) (hz : Mild z)
    (hc : Often (L.F.Centered z)) (n : dot z (L.F.signHalf _) = 0) :
    Detached z := by
  obtain ⟨r,hr,e⟩ := slowly n
  refine ⟨hz.tame, ?_⟩
  intro V y hy
  simp only [trace_eq, spin_one]
  apply le_antisymm
  · rw [← (hz.run _).dot_clip ((tame_run _).mpr hy) hr]
    refine le_trans (ink_le ?_) e.le
    pulse [hw,hc,hr.pos] with w h p
    have eq : ((L.slot .low b).run (.left V A) y).clip (-r) r =
        (L.slot .low b).run (.left V A) (y.clip (-r) r) := by simp [Score2.clip]
    rw [eq, Score2.pairing_eq, Score2.pairing_eq]
    exact w.sound.slot_pair_le (fun _ _ _ => rfl) h p.le (Score.inRange_clip _ (by linarith))
  · apply ink_nonneg
    pulse [hw,hc] with w h
    rw [Score2.pairing_eq]
    exact w.sound.slot_pair_nonneg (fun _ _ _ => rfl) h y

variable {x : ∀ [Tick], Cross L b c}

/-- Detachment test using a full auxiliary crossing. -/
lemma Full.detached (f : Full x) (hz : Mild z) (hc : Often (L.F.Centered z))
    (branch : ∀ [Tick], x.Tile → Bool) (w : ∀ [Tick], Bool → (L.slot .high c).Flag A)
    (e : Hazy (x.low z) (x.mosaic.mix branch (fun k => x.high (w k)))) :
    Detached z := by
  apply det f.works hz hc
  apply le_antisymm
  swap
  · apply ink_nonneg
    pulse [f.works,hc] with a h
    rw [Score2.pairing_eq]
    exact a.sound.pair_signHalf_nonneg h
  let y : ∀ [Tick], (L.slot .low b).Flag A := L.F.signHalf _
  have by' : Boxed y := by
    apply Boxed.of_fits
    · apply tame_iff.mpr
      apply moderate_one.of_le
      · pulse; exact dist_nonneg
      · pulse; exact dist_zero_bound (L.F.inRange_signHalf _) zero_le_one
    · unfold Fits
      pulse
      exact (L.F.inRange_signHalf _).mono (neg_le_neg cap_ge) cap_ge
  refine (f.passLeft.lift_le ⟨hz.tame,hz.approx wide_cap⟩ by').trans ?_
  have ez : Hazy (x.left.flag z) (x.low z) := (f.haze_specL hz.tame).symm
  have ey : Hazy (x.left.flag y) (x.low y) := (f.haze_specL by'.tame).symm
  have ty : Tame (x.left.flag y) := f.passLeft.tame by'.tame
  change dot (x.left.flag z) (x.left.flag y) ≤ 0
  rw [ez.gsubst_dot ty, dot_comm, ey.gsubst_dot (f.opens.low hz.tame), dot_comm,
    e.gsubst_dot (f.opens.low by'.tame), dot_comm]
  rw [← ink_zero]
  apply ink_le
  pulse [f.opens.live] with live
  exact (live.scaled_sign_half branch w).le

end Cross

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
