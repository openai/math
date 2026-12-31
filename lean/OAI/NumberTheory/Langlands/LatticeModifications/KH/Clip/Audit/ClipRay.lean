module

public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.Audit.ClipAudit
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip.ClipTile

/-!
# Clip on a ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

namespace Audit

open Supply PIT Pillar

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
  {h : Holders p} {σ : Type} {O : Orchard σ}
variable (z : Audit s h O)
variable (g : Paycheck.Award M) (f : ℚ →+ O.Fee)
  (a : ℚ) (x : Qty) (d : ℝ) (R : ℝ → ℝ)

local notation "Lives" => XP.Live s.F a x

abbrev wall (y : ℚ) (r : ℝ) : z.Cuts := z.K g y ⊔ z.D r

def tile (i) : Tile ((p i).eval (z.obj i)) where
  K y := z.K g y i
  V y := z.V (f y) i
  shift y := z.bar (y*d) i

set_option backward.isDefEq.respectTransparency.types false in
structure Ray : Prop where
  pos : 0 < d
  live {y} : Lives y → O.Live (z.q.z z.A) (f y)
  le {y w} : y ≤ w → f w ≤ addC (f y) ((w - (y : ℝ)) * d)
  cont : Continuous R
  pay {y} : Lives y → O.pay (z.q.z z.A) (f y) = d * ∫ t in (0 : ℝ)..y, R t
  room (l r u v) : u < v → v ≤ r → ∀ᶠ i in s.U.f, (z.tile g f d i).Room l r u v
  inc {y} : Lives y →
    (z.q.coin z.A).Light ((g.panel h y).on z.A) ((z.q.panel (f y)).on z.A)
  rate {y r} : Lives y → 0 < r →
    z.purse.pays (fun i => gap ⊤ (z.wall g y r i)) (r * R y)
  anti {y w r} : Lives y → Lives w → y ≤ w → 0 < r →
    z.purse.Light (z.K g w) (z.wall g y r)

namespace Ray

variable {z g f a x d R} (c : z.Ray g f a x d R) {y w : ℚ}
include c

lemma price (hy : Lives y) :
    z.purse.pays (fun i => gap ⊤ (z.V (f y) i)) (d * ∫ t in (0 : ℝ)..y, R t) :=
  (c.pay hy) ▸ z.ready.pay z.post (c.live hy)

lemma keep (hy : Lives y) : z.purse.Light (z.K g y) (z.V (f y)) := by
  rw [← z.seen_K]
  exact (z.seen_light ..).mpr (c.inc hy)

lemma shift (hy : Lives y) (hw : Lives w) (e : y ≤ w) :
    z.purse.Light (z.act ((w - (y : ℝ))*d) (z.V (f y))) (z.V (f w)) := by
  have p := mul_nonneg (sub_nonneg.mpr (Rat.cast_le (K := ℝ) |>.mpr e)) c.pos.le
  have l := (c.live hy).valid
  exact (z.V_move l p).1.trans (z.V_anti (c.live hw).valid (l.shift z.sound p) (c.le e))

lemma total (hy : Lives y) (hw : Lives w) :
    z.purse.pays (fun i => (z.tile g f d i).subtotal y w)
      (∫ t in (y : ℝ)..w, -(d * R t)) := by
  have h := Filter.Tendsto.sub (c.price hy) (c.price hw)
  simp only [← sub_div] at h
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left
      (c.cont.intervalIntegrable (0:ℝ) _) (c.cont.intervalIntegrable _ _),
    mul_sub, neg_sub]
  exact h

theorem cuts (hy : Lives y) (hw : Lives w) (e : y < w) :
    z.purse.Light (z.V (f w)) (z.wall g y ((w - (y : ℝ))*d)) ∧
    z.purse.Light (z.V (f w) ⊓ z.D ((w - (y : ℝ))*d))
      (z.act ((w - (y : ℝ))*d) (z.V (f y))) := by
  have n (u v : ℚ) (e : u < v) : 0 < ((↑(v-u)) : ℝ) * d :=
    mul_pos (Rat.cast_pos.mpr (sub_pos.mpr e)) c.pos
  have mid (u) (l : y ≤ u) (r : u ≤ w) : Lives u :=
    ⟨hy.white,hy.nonneg.trans l,r.trans hw.le⟩
  rw [← Rat.cast_sub]
  unfold Cash.Light Cash.pays
  simp only [div_eq_mul_inv]
  refine clip (z.tile g f d) (z.purse.pos.mono fun i h => inv_nonneg.mpr h.le)
    e ((continuous_const (y := d)).mul c.cont).neg (fun _ _ _ => c.room _ _ _ _)
    ?_ ?_ ?_ ?_ ?_ <;> simp only [← div_eq_mul_inv]
  · exact c.total hy hw
  · intro u v l t r
    simp only [Pi.neg_apply, Pi.mul_apply, neg_div, mul_neg, ← mul_assoc, ← Rat.cast_sub]
    exact Filter.Tendsto.neg (c.rate (mid v (l.trans t.le) r) (n u v t))
  · intro u l r
    have h := c.shift (mid u l r) hw r
    rw [← Rat.cast_sub] at h
    exact h
  · exact fun u l r => c.anti hy (mid u l.le r) l.le (n _ _ e)
  · exact fun u l r => c.keep (mid u l.le r)

theorem interlock (hy : Lives y) (hw : Lives w) (e : z.q.W ≤ (w - (y : ℝ))*d) :
    z.purse.Light (z.V (f w)) (z.wall g y z.q.W) ∧
    z.purse.Light (z.V (f w) ⊓ z.D z.q.W) (z.V (addC (f y) z.q.W)) := by
  have t := Rat.cast_lt.mp (sub_pos.mp (pos_of_mul_pos_left (z.pos.trans_le e) c.pos.le))
  exact ⟨(c.cuts hy hw t).1.trans ((Cash.Light.refl _).sup <|
    Cash.light_of_le (.of_forall (z.D_anti z.pos.le e))),
    z.broaden_embed (c.live hy).valid z.pos.le e (c.cuts hy hw t).2⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Two-step clip using a neighbor.

Clipping here means comparing horizontal award ranges with
vertical payments at the same or slightly different orders
of vanishing. The horizontal awards (`g'`) needn't themselves
give a Ray; we have a Ray for the neighbor (`g`). Assume
incidence + a comparison at the measurement window:
our award covers the neighbor's at the next order.
Then get the Paycheck clip over a two-step order increment.
-/
theorem paycheck {δ : ℚ} (pos : 0 < δ) (width : z.q.W ≤ δ*d) {g' : Paycheck.Award M}
    (inc : ∀ {y}, Lives y →
      (z.q.coin z.A).Light ((g'.panel h y).on z.A) ((z.q.panel (f y)).on z.A))
    (slide : ∀ {y}, Lives y → Lives (y+δ) →
      z.purse.Light (z.K g (y+δ)) (z.wall g' y z.q.W)) :
    Paycheck.Clip z.q f a (δ+δ) g' x z.A := by
  refine ⟨inc, ?_, ?_⟩
  · intro y hy hw
    have lo : y ≤ y+δ := le_add_of_nonneg_right pos.le
    have hi : y+δ ≤ y+(δ+δ) := by linarith
    have mid : Lives (y+δ) := ⟨hy.white, hy.nonneg.trans lo, hi.trans hw.le⟩
    change (z.q.coin z.A).Light _ (((g'.panel h y).on z.A : z.Gears) ⊔ (Paycheck.deep h).on z.A)
    rw [← z.seen_light, z.seen_sup, z.seen_K, z.seen_deep]
    apply (c.interlock mid hw ?_).1.trans
    · unfold wall
      rw [← sup_eq_left.mpr (le_sup_right : z.D _ ≤ z.K g' y ⊔ z.D z.q.W)]
      exact (slide hy mid).sup (Cash.Light.refl _)
    · rw [← Rat.cast_sub, ← add_assoc, add_sub_cancel_left]
      exact width
  · intro y hy hw
    change (z.q.coin z.A).Light (_ ⊓ ((Paycheck.deep h).on z.A : z.Gears)) _
    rw [← z.seen_light, z.seen_inf, z.seen_deep, z.seen_push]
    apply (c.interlock hy hw ?_).2.trans (z.V_move (c.live hy).valid z.pos.le).2.1
    rw [← Rat.cast_sub, add_sub_cancel_left]
    exact width.trans (mul_le_mul_of_nonneg_right
      (Rat.cast_le.mpr (le_add_of_nonneg_right pos.le)) c.pos.le)

end Ray
end Audit
end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
