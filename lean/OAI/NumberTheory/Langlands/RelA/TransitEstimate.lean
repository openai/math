module

public import OAI.NumberTheory.Langlands.Score2.Thin
public import OAI.NumberTheory.Langlands.RelA.Conveys
import OAI.NumberTheory.Langlands.RelA.Rank
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Transport estimates for tapering flags
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.RelA

section Cone

variable {X Y : Type*}
variable [MetricSpace X] [Zero X] [MetricSpace Y] [Zero Y]
variable {R : X → Y → Prop} {e : ℝ}

private structure Control (R : X → Y → Prop) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  sq : ∀ {x y x' y'}, R x x' → R y y' → |dist x y ^ 2 - dist x' y' ^ 2| ≤ e ^ 2
  zero : R 0 0

private theorem of_sq_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (h : |a^2-b^2| ≤ e^2) : |a-b| ≤ e := by
  obtain ⟨h₀,h₁⟩ := abs_le.mp h
  refine abs_le.mpr ⟨?_,?_⟩
  · have : b ≤ a+e := le_of_sq_le_sq (by nlinarith) (by linarith)
    linarith
  · have : a ≤ b+e := le_of_sq_le_sq (by nlinarith) (by linarith)
    linarith

variable {x y z : X} {x' y' z' : Y}

private theorem Control.error (h : Control R e) (hx : R x x') (hy : R y y') :
    |dist x y - dist x' y'| ≤ e :=
  of_sq_error dist_nonneg dist_nonneg h.nonneg (h.sq hx hy)

private theorem Control.pair (h : Control R e) (hx : R x x') (hy : R y y') :
    |pairing x y - pairing x' y'| ≤ 2 * e ^ 2 := by
  unfold pairing
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp (h.sq hx hy), abs_le.mp (h.sq hx h.zero),
    abs_le.mp (h.sq hy h.zero)]

private theorem Control.add [CAT0Cone X] [CAT0Cone Y] (h : Control R e) (hx : R x x') (hy : R y y') (hz : R z z')
    (hw : ∃ w, R (coneAdd x y) w) :
    |dist (coneAdd x y) z - dist (coneAdd x' y') z'| ≤ 6 * e := by
  obtain ⟨w,hw⟩ := hw
  have hlen : dist (coneAdd x' y') w ≤ 5 * e := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) h.nonneg)
    rw [dist_sq_eq, ← pairing_self, ← pairing_self, pairing_coneAdd_self]
    have h₁ := (abs_le.mp (h.pair hw hw)).1
    have h₂ := (abs_le.mp (h.pair hx hw)).2
    have h₃ := (abs_le.mp (h.pair hy hw)).2
    rw [pairing_coneAdd_self] at h₁
    rw [pairing_comm x, pairing_coneAdd_left] at h₂
    rw [pairing_comm y, pairing_coneAdd_right] at h₃
    linarith [(abs_le.mp (h.pair hx hx)).1, (abs_le.mp (h.pair hx hy)).1,
      (abs_le.mp (h.pair hy hy)).1, pairing_coneAdd_ge x' y' w, sq_nonneg e, pairing_comm x y]
  apply (abs_sub_le _ (dist w z') _).trans
  have hw' : |dist w z' - dist (coneAdd x' y') z'| ≤ dist (coneAdd x' y') w := by
    rw [abs_sub_comm]
    exact abs_dist_sub_le ..
  linarith [h.error hw hz]

end Cone

section Perturb

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable {x y z x' y' z' : X} {e : ℝ}

private theorem add_pert (hx : dist x x' ≤ e) (hy : dist y y' ≤ e) (hz : dist z z' ≤ e) :
    |dist (coneAdd x y) z - dist (coneAdd x' y') z'| ≤ 3 * e := by
  have h := dist_coneAdd_le x y x' y'
  apply abs_le.mpr
  constructor
  · linarith [dist_triangle4 (coneAdd x' y') (coneAdd x y) z z', dist_comm (coneAdd x y) (coneAdd x' y')]
  · linarith [dist_triangle4 (coneAdd x y) (coneAdd x' y') z' z, dist_comm z z']

private theorem pair_pert (hx : dist x x' ≤ e) (hy : dist y y' ≤ e)
    (hx' : dist x' 0 ≤ 1) (hy' : dist y 0 ≤ 1) :
    |pairing x y - pairing x' y'| ≤ 2 * e := by
  rw [two_mul]
  apply (abs_sub_le _ (pairing x' y) _).trans
  apply add_le_add
  · apply (abs_pairing_sub_le ..).trans
    simpa using mul_le_mul hx hy' dist_nonneg (dist_nonneg.trans hx)
  · rw [pairing_comm _ y, pairing_comm _ y']
    apply (abs_pairing_sub_le ..).trans
    simpa using mul_le_mul hy hx' dist_nonneg (dist_nonneg.trans hy)

private theorem perturb {a b c d u v : ℝ} (ha : |a-c| ≤ u) (hb : |b-d| ≤ u)
    (hc : |c-d| ≤ v) : |a-b| ≤ v + 2*u := by
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ha, abs_le.mp hb, abs_le.mp hc]

end Perturb

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X Y : C}
variable {R : RelA X Y}
variable {x y z : Score2 (Sb X)} {x' y' z' : Score2 (Sb Y)}
variable {δ A B r : ℝ}

theorem Conveys.dilate (h : R.Conveys x x' δ) (hr : 0 < r) :
    R.Conveys (dilate r x) (dilate r x') δ := by
  constructor <;> intro t <;> rw [Score2.dilate_ge _ hr, Score2.dilate_ge _ hr]
  exacts [h.fwd _, h.rev _]

private theorem cap_aux (h : R.Conveys x x' δ) (hd : R.defect (len C) ≤ δ) (t : ℝ) :
    dist (R.push ((x.cap B).ge t)) ((x'.cap B).ge t) ≤ δ := by
  rw [Score2.ge_cap, Score2.ge_cap]
  split_ifs
  · exact R.dist_push_top.trans hd
  · exact h.fwd _
  · exact R.dist_push_bot.trans hd

theorem Conveys.cap (h : R.Conveys x x' δ) (hd : R.defect (len C) ≤ δ) (B : ℝ) :
    R.Conveys (x.cap B) (x'.cap B) δ :=
  ⟨cap_aux h hd, cap_aux h.flip (by rwa [defect_flip])⟩

private def tracks (R : RelA X Y) (r A : ℝ)
    (x : Score2 (Sb X)) (x' : Score2 (Sb Y)) : Prop :=
  R.Conveys x x' (1000 * r^4) ∧
  x.InRange (-(2 * (A/r))) (2 * (A/r)) ∧
  x'.InRange (-(2 * (A/r))) (2 * (A/r))

private theorem tracking (hr : 0 < r) (ha : 0 ≤ A)
    (hd : R.defect (len C) ≤ 1000 * r^4) :
    Control (tracks R r A) (300 * r * A) where
  nonneg := by positivity
  sq := by
    rintro x y x' y' ⟨hx,hu,hu'⟩ ⟨hy,hv,hv'⟩
    rw [abs_sub_comm]
    calc
      _ ≤ _ := hx.dist_sq hy (show 0 ≤ 2 * (A/r) by positivity) hu hv hu' hv'
      _ = 64000 * (r*A)^2 := by field_simp; ring
      _ ≤ _ := by linarith [sq_nonneg (r*A)]
  zero := ⟨R.conveys_zero.mono hd, Score2.zero_inRange (by positivity),
    Score2.zero_inRange (by positivity)⟩

private theorem track_cap (hx : R.Conveys x x' (1000 * r^4)) (hr : 0 < r)
    (ha : 0 ≤ A) (hd : R.defect (len C) ≤ 1000 * r^4) :
    tracks R r A (x.cap (A/r)) (x'.cap (A/r)) := by
  have h : 0 ≤ A/r := by positivity
  exact ⟨hx.cap hd _, (x.range_cap h).mono (by linarith) (by linarith),
    (x'.range_cap h).mono (by linarith) (by linarith)⟩

theorem Conveys.error_add
    (hx : R.Conveys x x' (1000 * r^4))
    (hy : R.Conveys y y' (1000 * r^4))
    (hz : R.Conveys z z' (1000 * r^4))
    (hd : R.defect (len C) ≤ 1000 * r^4)
    (hr : 0 < r)
    (hu : x.Taper r A) (hu' : x'.Taper r A)
    (hv : y.Taper r A) (hv' : y'.Taper r A)
    (hw : z.Taper r A) (hw' : z'.Taper r A) :
    |dist (coneAdd x y) z - dist (coneAdd x' y') z'| ≤ 2000 * r * A := by
  have ha := hu.nonneg
  have hB : 0 ≤ A/r := by positivity
  have hu₀ := x.range_cap hB
  have hv₀ := y.range_cap hB
  have had : (coneAdd (x.cap (A/r)) (y.cap (A/r))).InRange (-(2*(A/r))) (2*(A/r)) := by
    rw [Score2.coneAdd_eq]
    exact (hu₀.add hv₀).mono (by linarith) (by linarith)
  have h := (tracking hr ha hd).add (track_cap hx hr ha hd)
    (track_cap hy hr ha hd) (track_cap hz hr ha hd)
    ⟨_, (R.conveys_pushScore had).mono hd, had, R.inRange_pushScore _ (by positivity)⟩
  apply (perturb (add_pert hu.tail hv.tail hw.tail)
    (add_pert hu'.tail hv'.tail hw'.tail) h).trans
  linarith [mul_nonneg hr.le ha]

theorem Conveys.error_dist
    (hx : R.Conveys x x' (1000 * r^4))
    (hy : R.Conveys y y' (1000 * r^4))
    (hd : R.defect (len C) ≤ 1000 * r^4)
    (hr : 0 < r)
    (hu : x.Taper r A) (hu' : x'.Taper r A)
    (hv : y.Taper r A) (hv' : y'.Taper r A) :
    |dist x y - dist x' y'| ≤ 2000 * r * A := by
  simpa using hx.error_add (R.conveys_zero.mono hd) hy hd hr hu hu'
    ((Score2.thin_zero.mono hu.nonneg).taper hr) ((Score2.thin_zero.mono hu.nonneg).taper hr) hv hv'

/-- No tail bound needed at the source. -/
theorem Conveys.close
    (hx : R.Conveys x x' (1000 * r^4))
    (hy : R.Conveys x y' (1000 * r^4))
    (hd : R.defect (len C) ≤ 1000 * r^4)
    (hr : 0 < r)
    (hu : x'.Taper r A) (hv : y'.Taper r A) :
    dist x' y' ≤ 400 * r * A := by
  have ha := hu.nonneg
  have h := (tracking hr ha hd).error (track_cap hx hr ha hd) (track_cap hy hr ha hd)
  rw [dist_self] at h
  apply (dist_triangle4 _ (x'.cap (A/r)) (y'.cap (A/r)) _).trans
  rw [dist_comm _ y']
  linarith [abs_le.mp h, hu.tail, hv.tail, mul_nonneg hr.le ha]

private theorem pair_unit
    (hx : R.Conveys x x' (1000 * r^4))
    (hy : R.Conveys y y' (1000 * r^4))
    (hd : R.defect (len C) ≤ 1000 * r^4)
    (hr : 0 < r) (hle : r ≤ 1)
    (hu : x.Taper r 1) (hu' : x'.Taper r 1)
    (hv : y.Taper r 1) (hv' : y'.Taper r 1) :
    |pairing x y - pairing x' y'| ≤ 200000 * r := by
  have h := (tracking hr zero_le_one hd).pair (track_cap hx hr zero_le_one hd)
    (track_cap hy hr zero_le_one hd)
  apply (perturb (pair_pert hu.tail hv.tail (hu.cap_norm hr) hv.norm)
    (pair_pert hu'.tail hv'.tail (hu'.cap_norm hr) hv'.norm) h).trans
  linarith [mul_le_mul_of_nonneg_left hle hr.le]

theorem Conveys.error_pair
    (hx : R.Conveys x x' (1000 * r^4))
    (hy : R.Conveys y y' (1000 * r^4))
    (hd : R.defect (len C) ≤ 1000 * r^4)
    (hr : 0 < r) (hle : r ≤ 1)
    (hu : x.Taper r A) (hu' : x'.Taper r A)
    (hv : y.Taper r B) (hv' : y'.Taper r B) :
    |pairing x y - pairing x' y'| ≤ 200000 * r * A * B := by
  rcases hu.nonneg.eq_or_lt with rfl|ha
  · simp [hu.eq_zero, hu'.eq_zero]
  rcases hv.nonneg.eq_or_lt with rfl|hb
  · simp [hv.eq_zero, hv'.eq_zero]
  have h := pair_unit (hx.dilate (inv_pos.mpr ha)) (hy.dilate (inv_pos.mpr hb)) hd hr hle
    (hu.unit hr ha) (hu'.unit hr ha) (hv.unit hr hb) (hv'.unit hr hb)
  simp only [pairing_dilate _ _ (inv_nonneg.mpr ha.le),
    pairing_dilate_right _ _ (inv_nonneg.mpr hb.le)] at h
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ha),
    abs_of_pos (inv_pos.mpr hb), inv_mul_le_iff₀ ha, inv_mul_le_iff₀ hb] at h
  linarith

end OAI.NumberTheory.Langlands.RelA
