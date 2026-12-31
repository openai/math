module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Marker

/-!
# Excluding deep shortfall near the infimum

Compare the low test string against prices at all fitted strings with
quarter shortfall and the same survey. For any of them, use the global
infimum bound. The radial inequality then gives an improved bound for
the original string if its shortfall is half or more. The slack in the
margin above the pre-loss bill yields a uniform improvement (`clearance`).
If the string is within that margin of the infimum itself, this is
impossible. The bounds are applied to *clipped* utility, which is also
enough to invoke the radial comparison without clipping.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set Filter Topology Sampling Scene Duo AG

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {f : Fan S} {T : Trait S} {N : Precision S} {D : Setting R}
  (P : Dome D f) (e : Season f F)

def Season.clearance : ℝ :=
  (e.radius / 4) / (e.finish - e.radius / 4)

variable {e}
lemma Season.Active.den (he : e.Active T N) : 0 < e.finish - e.radius / 4 := by
  rw [Season.finish]
  linarith only [he.start_pos, he.radius_pos]

lemma Season.Active.clearance (he : e.Active T N) : 0 < e.clearance :=
  div_pos (by have := he.radius_pos; positivity) he.den

private lemma chord {j v l r t : ℝ} (up : v ≤ j*t - 1) (deep : r / 2 ≤ l) (pr : 0 < r)
    (den : 0 < t - r/4) :
    v - j*l + (r/4)/(t-r/4) ≤ (t-l)/(t-r/4) * (v-j*(r/4)) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ den, add_mul, div_mul_cancel₀ _ den.ne']
  have lr : 0 ≤ l - r/4 := by linarith
  linarith only [mul_le_mul_of_nonneg_right up lr, deep]

namespace Dome

variable {P} {j : ℝ} {d : P.Fees} {u : e.Pair → EReal} {a : D.Stone}

lemma exclude (he : e.Active T N)
    (hm : P.Margin e j d)
    (hc : P.Recedes e a u)
    (nn : ∀ y, 0 ≤ u y)
    {M v : ℝ}
    (cap : ∀ y, P.marker e j d a y ≤ M)
    (vm : v ≤ 0)
    (floor : ∀ y, v ≤ clip M (u y) - P.marker e j d a y)
    {x : e.Pair} (low : clip M (u x) < P.marker e j d a x)
    (close : clip M (u x) - P.marker e j d a x < v + e.clearance) :
    x ∈ e.here ∧ e.shortfall x < e.radius / 2 := by
  have nb (y) : u y ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans_le (nn y)).ne'
  have xpos : 0 ≤ clip M (u x) :=
    (le_clip (nb x)).mpr ⟨(hm.bounds he a x).1.trans (cap x), nn x⟩
  have hx : x ∈ e.here :=
    by_contradiction fun z => (xpos.trans_lt low).ne' (P.marker_away _ _ _ _ z)
  refine ⟨hx, lt_of_not_ge fun deep => ?_⟩
  have ux := clip_eq_of_lt (nb x) (low.trans_le (cap x))
  let z := v + P.survey e a x d
  have up : z ≤ j * e.finish - 1 := (add_le_of_nonpos_left vm).trans (hm.range a x hx).2
  have cmp := hc x hx deep (z - j * (e.radius / 4)) (by
    intro y hy eq sh
    have b := floor y
    rw [P.marker_here _ _ _ _ hy, fare, eq, sh, le_sub_iff_add_le,
      ← add_sub_assoc] at b
    exact (EReal.coe_le_coe_iff.mpr b).trans (clip_le_self (nb y)))
  rw [← ux, EReal.coe_le_coe_iff] at cmp
  apply close.not_ge
  have b : z - j * e.shortfall x + e.clearance ≤ clip M (u x) :=
    (chord up deep he.radius_pos he.den).trans cmp
  rw [P.marker_here _ _ _ _ hx, fare]
  unfold z at b
  linarith only [b]

end Dome
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
