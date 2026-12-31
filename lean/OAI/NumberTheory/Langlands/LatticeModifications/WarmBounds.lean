module

public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# Using the activation API

Convenience bounds at warm endpoints; microscale helpers.
-/

@[expose] public section

noncomputable section

open Real Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Micro.soot_le {m : Micro} {x : ℝ} (h : x ≤ m.lg) :
    m.soot ≤ m.M ^ (-x) := by
  rw [soot, Real.rpow_def_of_pos (by positivity), mul_neg, sq]
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h m.lg_pos.le))

lemma BigMicro.soot {I : Type*} {U : UFrame I} {m : I → Micro}
    (h : BigMicro U m) (x : ℝ) :
    ∀ᶠ i in U.f, (m i).soot ≤ (m i).M ^ (-x) :=
  (h.lg.eventually (eventually_ge_atTop x)).mono fun _ hi => Micro.soot_le hi

lemma BigMicro.fired [ShellAPI] {I : Type*} {U : UFrame I} {m : I → Micro}
    (h : BigMicro U m) :
    ∀ᶠ i in U.f, Fired (m i) :=
  (show Tendsto m U.f (comap Micro.M atTop) from tendsto_comap_iff.mpr h).eventually ShellAPI.fire

open Compression Traj EN Digit ArithmeticIntersections.Meters

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Geo finiteKit} {M : Lab finiteKit}
  {P : PhysicalModel p H} {w : ℝ} {z : Msg ι Unit M}
  {K G t s : ℝ} {E : Env p ι} {T : Traj p ι} {x : E.WarmPair}

namespace Traj.Env.HoldsAt
variable (h : E.HoldsAt K T x G t s)
include h

lemma nonneg_G : 0 ≤ G := (abs_nonneg _).trans h.ready.moment

lemma upper_window : E.geom.Window 0 t x.upper := h.ready.upper

lemma lower_window : E.geom.Window 0 s x.lower := h.ready.lower

lemma upper_nonneg : 0 ≤ t := by obtain ⟨_, _, _, a, _⟩ := h.fits; exact a.nonneg

lemma lower_nonneg : 0 ≤ s := by obtain ⟨_, _, _, _, a⟩ := h.fits; exact a.nonneg

end Traj.Env.HoldsAt

namespace ShellLaws
variable {m : Micro} (k : ShellLaws m K P w z)
include k

lemma warm_pair (h : E.HoldsAt K T x G t s) (hst : s ≤ t) :
    |dist (E.run P z t x.upper) (E.run P z s x.lower) ^ 2 -
      z.disp H w * (t-s) ^ 2 * w| ≤ m.soot * t ^ 2 * w := by
  obtain ⟨_, _, b, ha, hb⟩ := h.fits
  have pair := k.fit_pair b ha hb
  rwa [max_eq_left hst, h.ready.dist_eq, ← add_mul, sub_add_cancel] at pair

lemma warm_diff (h : E.HoldsAt K T x G t s) (hst : s ≤ t) :
    |dist (E.run P z t x.upper) 0 ^ 2 - dist (E.run P z s x.lower) 0 ^ 2 -
      (z.disp H w * (t ^ 2 - s ^ 2) + 2 * x.moment * (t-s)) * w| ≤
      2 * m.soot * t ^ 2 * w := by
  obtain ⟨_, _, b, ha, hb⟩ := h.fits
  have : m.soot * s ^ 2 * w ≤ m.soot * t ^ 2 * w := by
    have hs := hb.nonneg
    have := k.model.pos
    gcongr
  obtain ⟨a,a'⟩ := abs_le.mp (k.fit_norm b ha)
  obtain ⟨c,c'⟩ := abs_le.mp (k.fit_norm b hb)
  have e := h.ready.norm_diff
  apply abs_le.mpr
  constructor
  · linear_combination a + c' + this - w * e
  · linear_combination a' + c + this + w * e

lemma warm_lower (h : E.HoldsAt K T x G t s) :
    |dist (E.run P z s x.lower) 0 ^ 2 -
      (z.disp H w * s ^ 2 + 2 * x.moment * s) * w| ≤
      m.soot * s ^ 2 * w + G ^ 2 * w := by
  obtain ⟨_, _, b, -, hb⟩ := h.fits
  obtain ⟨c,c'⟩ := abs_le.mp (k.fit_norm b hb)
  obtain ⟨e,e'⟩ := abs_le.mp h.ready.norm_lower
  have : 0 < w := k.model.pos
  apply abs_le.mpr
  constructor
  · linear_combination c + w * e
  · linear_combination c' + w * e'

end ShellLaws

namespace Traj.Env

/-- Lipschitz data before compression in physical units. -/
structure RawTiny (E : Env p ι) (P : PhysicalModel p H) (w : ℝ)
    (x y : E.Shell) (G ε : ℝ) : Prop where
  dist_le : dist (E.read P x) (E.read P y) ≤ G * ε * √w
  lon : |EN.lon (E.read P x) - EN.lon (E.read P y)| ≤ G * ε * w
  norm : |dist (E.read P x) 0 ^ 2 - dist (E.read P y) 0 ^ 2| ≤ G ^ 2 * ε * w

end Traj.Env

namespace ShellMoves

variable (k : ShellMoves P w z)
include k

lemma raw_tiny {x y : E.Shell} (hx : E.geom.valid x) (hy : E.geom.valid y) {G ε : ℝ}
    (h : E.geom.dSq x y ≤ (G * ε) ^ 2)
    (l : |E.geom.cost x - E.geom.cost y| ≤ G * ε)
    (n : |E.geom.dSq x E.geom.std - E.geom.dSq y E.geom.std| ≤ G ^ 2 * ε) :
    E.RawTiny P w x y G ε := by
  have hw := k.model.pos.le
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg ((abs_nonneg _).trans l) (sqrt_nonneg _))
    rw [k.read_pair E hx hy, mul_pow, sq_sqrt hw, mul_comm w]
    exact mul_le_mul_of_nonneg_right h hw
  · rw [k.read_lon E hx, k.read_lon E hy, ← mul_sub, abs_mul, abs_of_nonneg hw, mul_comm w]
    exact mul_le_mul_of_nonneg_right l hw
  · rw [k.read_norm E hx, k.read_norm E hy, ← mul_sub, abs_mul, abs_of_nonneg hw, mul_comm w]
    exact mul_le_mul_of_nonneg_right n hw

lemma warm_tiny {T'} {y : E.WarmPair}
    (hx : E.HoldsAt K T x G t s) (hy : E.HoldsAt K T' y G t s)
    {C ε : ℝ} (h : x.Tiny y C ε) :
    E.RawTiny P w x.upper y.upper C ε ∧ E.RawTiny P w x.lower y.lower C ε :=
  ⟨k.raw_tiny hx.upper_window.valid hy.upper_window.valid h.upper h.cost_upper h.norm_upper,
   k.raw_tiny hx.lower_window.valid hy.lower_window.valid h.lower h.cost_lower h.norm_lower⟩

end ShellMoves

end OAI.NumberTheory.Langlands.LatticeModifications
