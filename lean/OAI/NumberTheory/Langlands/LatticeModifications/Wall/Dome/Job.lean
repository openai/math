module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recede
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade
import OAI.NumberTheory.Langlands.LatticeModifications.Amplify

/-!
# Preparing a tape

Above a proper marker price, use a fitted-pair tape formed by clipping
the scaled deficit very near its infimum. The test on the low set
uses Chord exclusion and a selector hypothesis.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome

open Campaign
open Set Filter Topology Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {f : Fan S} {T : Trait S} {N : Precision S} {D : Setting R}
  (P : Dome D f) (e : Season f F)


private lemma min_scale_clip {v m M t : ℝ} {u : EReal} (up : v ≤ M)
    (hm : m ≤ 0) (pt : 0 < t) (nb : u ≠ ⊥) :
    min m ((clip M u - v) / t) =
      clip m (↑(t⁻¹) * u - ↑(t⁻¹ * v)) := by
  have low : m ≤ (M-v) / t := hm.trans (div_nonneg (sub_nonneg.mpr up) pt.le)
  induction u with
  | bot => contradiction
  | coe ux =>
    rw [clip_coe, ← EReal.coe_mul, ← EReal.coe_sub, clip_coe, ← mul_sub, ← div_eq_inv_mul,
      ← min_sub_sub_right, ← min_div_div_right pt.le, ← min_assoc, min_eq_left low]
  | top =>
    rw [EReal.mul_top_of_pos (by exact_mod_cast inv_pos.mpr pt), EReal.top_sub_coe,
      clip_top, clip_top, min_eq_left low]

variable {P e}

lemma fare_smul (a : D.Stone) (r j : ℝ) (d : P.Fees) (x) :
    P.fare e a (r*j) (r • d) x = r * P.fare e a j d x := by
  unfold fare
  rw [map_smul, smul_eq_mul, mul_assoc, mul_sub]

lemma gradient_smul {waves} (ws : ∀ r : ℝ, ∀ v, waves (r • v) = r • waves v)
    (w : S.duo.Panel → ℝ) (r j : ℝ) (d : P.Fees) :
    P.gradient waves (r • w) (r*j) (r • d) = r • P.gradient waves w j d := by
  unfold gradient
  have e : sumWave (r • w) = r • sumWave w := funext fun i => (mul_add r _ _).symm
  rw [e, ws, map_smul, smul_sub, smul_add, mul_smul]

lemma lower_gradient {waves} (ws : ∀ r : ℝ, ∀ v, waves (r • v) = r • waves v)
    {t : ℝ} (pt : 0 < t) {G w j d}
    (grad : t • G - P.gradient waves w j d ∈ P.M.special.gd.weak) :
    G - P.gradient waves (t⁻¹ • w) (t⁻¹*j) (t⁻¹ • d) ∈ P.M.special.gd.weak := by
  rw [gradient_smul ws, ← inv_smul_smul₀ pt.ne' G, ← smul_sub]
  exact P.M.special.gd.weak.smul_mem (inv_pos.mpr pt).le grad

lemma job_clipped {waves} (ws : ∀ r : ℝ, ∀ v, waves (r • v) = r • waves v)
    {j t m v M : ℝ} {G : P.Pic} {d Φ : P.Fees}
    (he : e.Active T N)
    (margin : P.Margin e j d)
    {w : S.duo.Panel → ℝ}
    (pt : 0 < t)
    (grad : t • G - P.gradient waves w j d ∈ P.M.special.gd.weak)
    {a : D.Stone} {u}
    (wave : e.C.duo.Wavy 1 w u)
    (nn : ∀ y, 0 ≤ u y)
    (ch : P.Recedes e a u)
    (cap : ∀ y, P.marker e j d a y ≤ M)
    {δ : ℝ} (sel : ∀ y ∈ e.here, clip M (u y) < P.marker e j d a y → δ ≤ P.survey e a y Φ)
    (vm : v ≤ 0)
    (floor : ∀ y, v ≤ clip M (u y) - P.marker e j d a y)
    (stop : m ≤ 0)
    (cut : m * t ≤ v + e.clearance) :
    P.Job waves e G Φ δ a m
      (fun x => min m ((clip M (u x) - P.marker e j d a x) / t)) := by
  have nb y : u y ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) (nn y)).ne'
  refine ⟨⟨_,_,_,1,_, lower_gradient ws pt grad, one_pos,
    wave.scale (inv_pos.mpr pt), ?_⟩, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [min_scale_clip (cap x) stop pt (nb x), P.marker_here _ _ _ _ hx, fare_smul]
  · intro x hx
    dsimp only
    have cp := cap x
    rw [P.marker_away _ _ _ _ hx] at cp ⊢
    have : 0 ≤ clip M (u x) := (le_clip (nb x)).mpr ⟨cp, nn x⟩
    rw [sub_zero, min_eq_left (stop.trans (div_nonneg this pt.le))]
  · intro x low
    have low' := (div_lt_iff₀ pt).mp ((min_lt_iff.mp low).resolve_left (lt_irrefl _))
    have lo := sub_neg.mp
      (low'.trans_le (mul_nonpos_of_nonpos_of_nonneg stop pt.le))
    have h := exclude he margin ch nn cap vm floor lo (low'.trans_le cut)
    exact ⟨by linarith only [he.radius_pos, h.2], sel x h.1 lo⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
