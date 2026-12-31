module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Shutter.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Funding
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Measure
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Ribbon slots are thin. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Tiles Angular TimeGroup Shutter
variable {K : Sky}

structure Thin (X : Shape K) (a u : ℝ) : Prop where
  nn : 0 ≤ a
  up : 0 ≤ u
  peak (z) : X.thick z ≤ a
  scale_le {z} (hz : X.thick z ≠ 0) : scale z ≤ u
  width {z x} (hx : X.thick x ≠ 0) (hz : X.thick (x*z) ≠ 0) : |z.1.toAdd| ≤ 1
  mass : X.thick.mass ≤ a
  gap {S : Static} {F : Surface K S} (hf : F.SlotLaw)
    {A : Alphabet} {x y : (F.slot X).Cut A} (h : x ≤ y) :
    (F.occ y).mass - (F.occ x).mass ≤ a * (rk y - rk x)

open Real

theorem thin_slot (r : Ribbon K) (s : Side) {b : Band} (hb : b.Good) :
    Thin (r.slot s b) (amp r s b) (exp 1 * exp b.t) := by
  have h := slot_in r s hb
  have hw : b.w ≤ 1 := by linarith [hb.ws]
  have he : b.basis s * b.m ≤ amp r s b := by
    apply mul_le_mul_of_nonneg_left _ (b.basis_pos s).le
    rw [le_div_iff₀ hb.wp, mul_comm _ b.m]
    apply mul_le_mul_of_nonneg_left _ hb.mp.le
    exact hw.trans r.D.ge
  rw [← r.slot_mass_eq hb s] at he
  refine ⟨(amp_pos _ _ hb).le, by positivity, h.1, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [scale, ← exp_add, exp_le_exp]
    linarith [(h.2 _ hz).2]
  · intro z x hx hz
    obtain ⟨h₁,h₂⟩ := h.2 _ hx
    obtain ⟨h₃,h₄⟩ := h.2 _ hz
    simp only [Prod.fst_mul, toAdd_mul] at h₃ h₄
    rw [abs_le]; constructor <;> linarith
  · exact (b.low_le s (.of_forall fun _ hz => (h.2 _ hz).1)).trans he
  intro S F hf A x y le
  refine (b.gap_low_le s (hf.occ_mono le) ?_).trans ?_
  · exact (hf.occ_le y).mono fun _ hh hz =>
      (h.2 _ ((lt_of_le_of_ne ((F.occ y).nonneg _) (Ne.symm hz)).trans_le hh).ne').1
  · change b.basis s * ((r.slot s b).side.mass _ - (r.slot s b).side.mass _) ≤ _
    rw [← hf.len_eq, ← hf.len_eq, Surface.len, Surface.len, ← mul_sub, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (rk_mono le))

variable {X : Shape K} {a u : ℝ}

theorem patch_thick {p : Shutter K} {z} (hz : p.patch X z ≠ 0) : X.thick z ≠ 0 :=
  (((p.patch X).nonneg z).lt_of_ne hz.symm |>.trans_le (p.patch_le X z)).ne'

namespace Thin

variable (h : Thin X a u) (p q : Shutter K)

include h

theorem crossing_le (z) : crossing X p q z ≤ u * a ^ 2 := by
  calc
    _ ≤ (p.patch X).mass * (u*a) := by
      rw [Profile.mass, ← integral_mul_const]
      apply integral_mono (Profile.integrable_interaction_row ..) ((p.patch X).integrable.mul_const _)
      intro x
      change _ * scale x * _ ≤ p.patch X x * _
      rw [mul_assoc]
      by_cases hz : p.patch X x = 0
      · rw [hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h.scale_le (patch_thick hz)) ((q.patch_le ..).trans (h.peak _))
          ((q.patch X).nonneg _) h.up) ((p.patch X).nonneg _)
    _ ≤ a * (u*a) := mul_le_mul_of_nonneg_right ((p.patch_mass X).trans h.mass) (mul_nonneg h.up h.nn)
    _ = _ := by ring

end Thin
end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
