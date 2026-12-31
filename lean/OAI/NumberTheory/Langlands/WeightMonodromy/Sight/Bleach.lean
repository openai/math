module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Spoke
public import OAI.NumberTheory.Langlands.AR.Room.Prism

/-!
# Paying tolls by coloring

A pad of known mass is nearly filled by a color (as a room
point). Flowing colors with no debit pays the toll in the opposite
direction via the filling error alone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

section

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C} {B : Shares} {w v : PosReal}

/-- Source colors fill the pad to relative error δ.
If colors flow inside the target pad then this costs at most δ
also for flowing pads, even in the opposite direction. -/
theorem bleach (F : Win.RawFlow X w v B) {pad color : B → Win.Raw X w}
    {target : Win.Raw X v} {m δ : ℝ}
    (hp : ∀ j, rk (pad j) = w * m)
    (ht : rk target = v * m)
    (hc : ∀ j, gap (pad j) (color j) ≤ w * m * δ)
    (hf : F.map color ≤ target) :
    gap target (F.map pad) ≤ v * m * δ := by
  have h (a : ℝ) : v.val / w.val * B.avg (fun _ => w * a) = v * a := by
    rw [B.avg_const, F.total, one_mul, ← mul_assoc, div_mul_cancel₀ _ w.property.ne']
  have eq : rk target = rk (F.map pad) := by simp only [ht, F.length, hp, h]
  rw [gap, eq, inf_comm, ← gap]
  calc
    _ ≤ gap (F.map pad) (F.map color) := gap_anti_right hf _
    _ ≤ _ := F.gap_le _ _
    _ ≤ v.val / w.val * B.avg (fun _ => w * m * δ) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg v.property.le w.property.le)
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (B.wt j).property.le
    _ = _ := by simp only [mul_assoc, h]

end

variable {Ω Ξ I : Type} {n : I → ℝ} {R S : AR n} {P : AR.Passive (Ω × Ξ) R S}
    {i : I} {x : R.C} {e : R.Stationary} {Q : R.Room e i x}

structure Paint (w : PosReal) (pad : Sb (R.gen x)) (q : Q) (m δ : ℝ) : Prop where
  rank : rk pad = m
  le : q ≤ Q.prism.strip 0 w pad
  fill : gap (Q.prism.strip 0 w pad) q ≤ w * m * δ

open ArithmeticGeometry.Langlands.Adic

variable {L : Panel.Law (Ω × Ξ)} (hp : P.Valid L)
    {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {G : Type}
    {r : Slate G Key} {s : Shot r.q} (F : CellFlow P i x r s)

include hp in
theorem toll_paint
    (pads : s.B → Sb (R.gen x)) (pad : Sb (R.gen x))
    {m δ} (qs : s.B → Q) (q : Q)
    (hs : ∀ j, Paint r.w (pads j) (qs j) m δ)
    (ht : Paint r.v pad q m δ)
    (us : s.B → Win.Raw (R.win i x) r.w) (u : Win.Raw (R.win i x) r.v)
    (ls : ∀ j, Q.lift (us j) = qs j) (lt : Q.lift u = q)
    (hf : F.map (fun j => leftRaw P i x (us j)) ≤ leftRaw P i x u) :
    toll F (fun j => R.sp i (pads j) 0 r.w) (R.sp i pad 0 r.v) ≤ r.v * m * δ := by
  apply bleach F (color := fun j => leftRaw P i x (us j))
  · intro j
    rw [rk_left hp, R.rk_sp, sub_zero, max_eq_left r.w.property.le, (hs j).rank]
  · rw [rk_left hp, R.rk_sp, sub_zero, max_eq_left r.v.property.le, ht.rank]
  · intro j
    rw [gap_left hp, ← Q.gap_lift, ← Q.prism_strip, ls]
    exact (hs j).fill
  · refine hf.trans (P.winSub_mono ?_)
    rw [← Q.lift_le, ← Q.prism_strip, lt]
    exact ht.le

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
