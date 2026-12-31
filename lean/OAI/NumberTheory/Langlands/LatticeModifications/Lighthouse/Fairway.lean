module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Crosswind

/-! Broad color from lane overhead. Tickets on a launch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

variable {v : Arena B M} {Q : Ministry.Floor v.wheel h e}
  {f : Feather s v.F} {θ : e.O.Prices v.m.Q}
  {i : Sail e x} {k : Sail e y} {a : v.Ramp x} {q : Duo x y v}

lemma via_lanes (price : e.Barometric v.m f θ) (lanes : v.m.HasLanes)
    {j : ℚ} (pos : 0 < j) {w : Qty} (sup : v.F.supports w)
    (le : j • v.F.extend v.m.overhead ≤ w) :
    Broad e v.wheel f.paint w j := by
  have nn := Face.extend_nonneg price.mount.nonneg
  have p : 0 < (j : ℝ) := by exact_mod_cast pos
  refine ⟨⟨sup, (smul_nonneg pos.le nn).trans le, ?_⟩, p, ?_⟩
  · intro r hr
    obtain ⟨k, h⟩ := lanes r hr
    exact ⟨k, (mul_pos pos h).trans_le (le _)⟩
  · apply price.wide_paint p
    intro i
    have h : j * v.F.extend v.m.overhead i ≤ w i := le i
    rw [Face.extend_apply, dite_eq_left i.property] at h
    change (j : ℝ) * (v.m.overhead i : ℝ) ≤ (w i : ℝ)
    exact_mod_cast h

private lemma whiteWidth {G : Face} {H : G → ℚ} {w : Qty} {c : ℚ}
    (nn : 0 ≤ H) (pos : 0 < c)
    (t : G.White (w - c • G.extend H)) : G.White w := by
  have le := sub_le_self w (smul_nonneg pos.le (Face.extend_nonneg nn))
  refine ⟨?_, t.nonneg.trans le, fun r hr => ?_⟩
  · have k : G.supports (c • G.extend H) := by rw [← map_smul]; apply Face.supports_extend
    simpa using t.supports.add k
  · obtain ⟨j,h⟩ := t.positive r hr
    exact ⟨j,h.trans_le (le _)⟩

private lemma lane_le (g : Launched Q f θ i k q) {b j : ℚ} (hj : j ∈ Window b) :
    j • v.F.extend v.m.overhead ≤
      ((q.C + 1)*b) • (x.F.extend x.H + y.F.extend y.H) := by
  -- need positivity total; from overhead≤ C • sum.
  have s := g.loose.saddle
  have z := v.F.extend_mono s.overhead
  rw [map_smul, map_add, Face.extend_extendTo s.left.sub, Face.extend_extendTo s.right.sub] at z
  let d := x.F.extend x.H + y.F.extend y.H
  have nn : 0 ≤ d := by
    intro t
    exact nonneg_of_mul_nonneg_right
      (((Face.extend_nonneg g.barometric.mount.nonneg).trans z) t) s.pos
  apply (smul_le_smul_of_nonneg_left z hj.1.le).trans
  rw [smul_smul, mul_comm j]
  exact smul_le_smul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hj.2 hj.1.le
      (add_nonneg s.pos.le zero_le_one)) nn

lemma Launched.row_aux (g : Launched Q f θ i k q) (basic : Q.Basic)
    (nx : 0 ≤ x.H) (ny : 0 ≤ y.H)
    {b : ℚ} {a : Bracket x y} (ha : Bracket.Open q b a)
    {j} (hj : j ∈ Window b) :
    FundedRow Q f.paint i k ((q.C + 1)*b) a j := by
  let c := (q.C + 1)*b
  have p : 0 < c := mul_pos (add_pos g.loose.saddle.pos zero_lt_one) (hj.1.trans_le hj.2)
  let X := c • x.F.extend x.H
  let Y := c • y.F.extend y.H
  let u := a.left.width - X
  let z := a.right.width - Y
  have wx : x.F.White u := g.left.white ha.left
  have wy : y.F.White z := g.right.white ha.right
  have hx := whiteWidth nx p wx
  have hy := whiteWidth ny p wy
  have sx := g.loose.saddle.left.sub
  have sy := g.loose.saddle.right.sub
  have sw : v.F.supports (width a) :=
    (hx.supports.mono sx).add (hy.supports.mono sy)
  have ew : width a = X + Y + (u + z) := by unfold width u z; abel
  have le := lane_le g hj
  rw [smul_add] at le
  have total := via_lanes g.barometric g.lanes hj.1 sw
    (le.trans (by rw [ew]; exact le_add_of_nonneg_right (add_nonneg wx.nonneg wy.nonneg)))
  have rx := via_lanes g.barometric g.lanes hj.1 (sw.sub (wx.supports.mono sx))
    (le.trans (by rw [ew, add_sub_assoc, add_sub_cancel_left]; exact le_add_of_nonneg_right wy.nonneg))
  have ry := via_lanes g.barometric g.lanes hj.1 (sw.sub (wy.supports.mono sy))
    (le.trans (by rw [ew, add_sub_assoc, add_sub_cancel_right]; exact le_add_of_nonneg_right wx.nonneg))
  have tx := g.left.yaw basic ha.left
  have ty := g.right.yaw basic ha.right
  exact ⟨⟨ha.closed, ha.badge⟩, total,
    ⟨hx, tx, Or.inr ⟨_, u, (sub_add_cancel ..).symm, rx, tx⟩⟩,
    ⟨hy, ty, Or.inr ⟨_, z, (sub_add_cancel ..).symm, ry, ty⟩⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
