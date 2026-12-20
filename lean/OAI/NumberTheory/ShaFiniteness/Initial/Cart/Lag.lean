module
public import OAI.NumberTheory.EllipticRank.Low.Advance

/-!
# Paying with a delayed bid

We must cool a mask (cold relation) on more wires than
OAI.NumberTheory.EllipticRank.Low explicitly reserved. The depth budget can overrun
by a fixed amount. Insert black frames — lagging never increases
total price. See OAI.NumberTheory.EllipticRank.Low.Lag, .Advance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

namespace Shoot
variable {r : Reel} {q : Cold r.C} (s : Shoot q) {a : r.sig.Wire}

def behind (n : ℕ) (U : Film s.hall a) :=
  Rush q.toCompiler (fun j => s.budget j + 8*n) (fun _ : Probe.solo => U)

theorem catch_up {U : Film s.hall a} {n : ℕ} (h : s.behind (n+1) U) :
    s.behind n (s.lag U) := by
  intro I g hg j hj
  obtain ⟨j,rfl⟩ := hj
  refine q.piece (fun k => tick (j k) = 0) (by is_internal) ?_ ?_
    ((s.wall (A := fun _ => a) (by legal)).1 g hg _ (isInternal_arr j))
    (h g hg (fun k => prev (j k)) (by is_internal))
  · intro k h; rw [frame_lag,ite_eq_left h]
    exact ⟨rfl, le_add_of_nonneg_right (by positivity)⟩
  · intro k h; rw [frame_lag,ite_eq_right h]
    refine ⟨rfl,?_⟩
    unfold budget
    push_cast
    linarith [tick_prev h]

end Shoot

namespace Booth
variable (b : Booth) {w : b.W}

theorem lag_bid {n} {U : Film b.cold w} {u : b.C.Zone w}
    (h : b.s.spool.Script U) (k : b.s.behind n U)
    (e : Screens U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total U / b.t.unit).val := by
  induction n generalizing U with
  | zero =>
    refine b.ht_vs _ ⟨fun _ => h,?_⟩ e
    unfold Shoot.behind at k
    simp only [Nat.cast_zero,mul_zero,add_zero] at k
    exact k
  | succ _ ih =>
    have a := ih (b.s.spool.lag_script h) (b.s.catch_up k) (e.lag h)
    change (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total (b.s.lag U) / b.t.unit).val at a
    have d := div_le_div_of_nonneg_right (b.total_lag U) b.t.pos.le
    rtrop only [a,d,b.le]

def soon {w' : b.reel.K.Wire} (n : ℕ) (U : b.Q.C.Zone w') :=
  Quick (r := b.reel) b.pair.cold.toCompiler (b.s.start + 8*n) U

theorem beat_soon {n} {U : b.Q.C.Zone (core w)} {u : b.C.Zone w}
    (k : b.soon n U) (e : b.pale.Hit U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.Q.ht U / b.s.unit).val := by
  have script : b.s.spool.Script (b.white U) := by intro _ _ _; exact le_rfl
  have ready : b.s.behind n (b.white U) := by
    intro _ _ _ j _
    simp only [b.frame_white e.has]
    unfold soon at k
    refine k.fast.relax (fun i => ?_)
    unfold Shoot.budget
    linarith [(Shoot.bounds (j i)).1]
  have h := b.lag_bid script ready e.screens
  rw [total_sum] at h
  simp only [b.frame_white e.has] at h
  rw [b.s.sum_const] at h
  rw [← mul_div_mul_left _ _ b.s.count_pos.ne']
  exact h

theorem soon_image_prod {x y z : b.reel.K.Wire} {U : b.Q.C.Zone x} {V : b.Q.C.Zone y} {n}
    (h : b.soon 0 U) (k : b.soon n V) (f : b.reel.K.Arr (Knobs.prod x y) z) :
    b.soon (n+1) ((U.prod V).image f) := by
  let g : Probe.solo → Probe.solo := fun i => i
  unfold soon Quick at *
  have p := Compiler.Fast.product g (fun _ => x) (fun _ => y)
    (U := fun _ => U) (h.relax (by intro; simp)) k
  exact (p.image g (fun _ => Knobs.prod x y) (fun _ => z) (fun _ => f)).relax
    (by intro; push_cast; linarith)

end Booth
end OAI.NumberTheory.EllipticRank.Low
