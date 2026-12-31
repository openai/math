module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.LatticeModifications.PrefixContact
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.CategoryTheory.Langlands.ReductionContact
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.Normal.Gaussian

/-! Finite-time contact comparison for printed vocal scores. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good

open CategoryTheory.Langlands Geometry.Langlands
open Real EN LForm

variable [GenericKit.{0}] [VelocityKit.{0}] [BT.AptAPI.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
  [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} (h : V.Good)
  {A : Lab K} (x y : RayBeam (State G A))

include h in
public lemma contact {T d z : ℝ} (hT : 0 < T) (hd : 0 ≤ d) (s t : ℝ)
    (hz : 0 ≤ z)
    (hs : dist (x.point T) (y.point T) * z ≤ T*(s-t)-d) :
    gap (genRed d ((V.score x.dir).ge s)) (genRed d ((V.score y.dir).ge t)) ≤
      dist (x.point T) (y.point T) * exp (-(z^2)/2) := by
  apply (gap_genRed_le_velocity _ _ _ _ hd hT).trans
  change gap (((R.base A).velocity _).ray _ _) (shift (((R.base A).velocity _).ray _ _) _) ≤ _
  rw [← h.cold A, h.ray, h.ray, x.dir_ray hT.le, y.dir_ray hT.le]

  apply (gap_shift_antitone _ _ hs).trans
  dsimp only
  rw [← integral_max_displacement, h.disp, dist_comm (y.point T),
      Normal.gaussian_sq_call dist_nonneg]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  rw [Normal.call]
  apply (sub_le_self _ (mul_nonneg hz (Normal.tail_pos z).le)).trans
  rw [Normal.density]
  have : 1 ≤ √(2*π) := by rw [one_le_sqrt]; linarith [two_le_pi]
  exact mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀ this)

include h in
public lemma tiny_gap {T d s t p : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hd : 0 < d)
    (hxy : dist (x.point T) (y.point T) ≤ T/(4*p^6))
    (hs : d/T + p⁻¹ ≤ s-t) :
    gap (genRed d ((V.score x.dir).ge s)) (genRed d ((V.score y.dir).ge t)) ≤
      d * exp (-(p^10)) := by
  have hp' := zero_lt_one.trans_le hp
  set z := 2*p^5
  have hz : 1 ≤ z := by unfold z; linarith [one_le_pow₀ hp (n := 5)]
  have zp := zero_lt_one.trans_le hz
  set D := d + T/(2*p)
  have hd' : d ≤ D := le_add_of_nonneg_right (by positivity)
  have Dp := hd.trans_le hd'
  have b : dist (x.point T) (y.point T) * z ≤ T/(2*p) := by
    apply (mul_le_mul_of_nonneg_right hxy zp.le).trans_eq
    unfold z
    field_simp
    ring

  have b' : T/(2*p) ≤ T*(s-t)-D := by
    unfold D
    rw [le_sub_iff_add_le]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs hT.le)
    apply le_of_eq
    field_simp
    ring
  rw [← div_le_iff₀' hd]
  apply (mono_gap_genRed _ _ hd').trans
  change _ / D ≤ _
  rw [div_le_iff₀' Dp]
  apply (h.contact x y hT Dp.le _ _ zp.le (b.trans b')).trans
  apply mul_le_mul _ _ (exp_pos _).le Dp.le
  · exact ((le_mul_of_one_le_right dist_nonneg hz).trans b).trans
      (le_add_of_nonneg_left hd.le)
  · rw [exp_le_exp]
    unfold z
    linarith only [show 0 ≤ p^10 by positivity]


include h in
public lemma contactLaw {r : RateAtlas K} {p : Nat.Primes}
    (Q : Choir r G p) (u : Tuner) :
    (V.vox Q u).ContactLaw := by
  intro Leg _ c ch m l x S S' hx hy T d hT hd hxy s t hs
  rw [Vox.leaf_eq _ _ hx, Vox.leaf_eq _ _ hy]
  apply h.tiny_gap _ _ (one_le_two.trans m.two_le_peak) hT hd hxy
  rwa [add_sub_add_left_eq_sub]

end OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good
