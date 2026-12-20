module

public import OAI.NumberTheory.ShaAV.Disc.Solve
public import OAI.NumberTheory.ShaAV.Disc.Realize
public import OAI.NumberTheory.ShaAV.Disc.Estimates
public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Affine estimates from the solution
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

lemma disc_mem {ι : Type*} [Finite ι] {w : World} {x : ι → ℂ} {r : ℝ}
    (hx : w.sup x < r) : x ∈ w.disc (fun _ => r) :=
  fun i => (w.le_sup x i).trans_lt hx

namespace Budget

variable {X : AV} {p : X.Params} {s : p.System 0} {w : World} {C : ℝ}
  [SmoothKit] (h : Budget s w C)
include h

lemma origin_gauss (j) : w.Gauss (fun _ => solveRadius C) ((p.arc 0).coord j) (C ^ 2) :=
  arc_zero_aff p j ▸ h.gauss_aff j

lemma converges : p.Converges w (fun _ => solveRadius C) :=
  fun j => (h.origin_gauss j).converges

lemma ready : Ready s w C where
  toBudget := h
  zero := disc_at_zero ..
  ne ht := (h.converges.point (disc_mem ht)).1
  eval ht := h.converges.eval (disc_mem ht)
  analytic j := (h.converges.hasSeries j).analytic
  bound ht := w.sup_le (sq_nonneg _) fun j => by
    rw [(h.converges.point (disc_mem ht)).2 j]
    exact (h.origin_gauss j).bound _ (disc_mem ht)
  inverse {y} hy ha ht := by
    refine disc_eq hy fun j => ?_
    simpa only [arc_zero_aff, eval_zero, sub_zero] using
      (h.sum_aff hy (disc_mem ha) (by rw [eval_zero, sub_zero]; exact disc_mem ht) j).symm
  lip {u t} hu ht := by
    have hu' := disc_mem (h.relax hu)
    refine w.sup_le (by mist only [h.one]) fun j => ?_
    rw [Pi.sub_apply, (h.converges.point hu').2 j,
      (h.converges.point (disc_mem (h.relax ht))).2 j]
    have ht' : w.sup t < solveRadius C / w.loss 2 := by mist only [ht, h.two]
    have hl : 0 ≤ w.sup (u - t) / solveRadius C := by mist only [h.one]
    refine ((h.origin_gauss j).lipschitz hu' (disc_mem ht') hl ?_).trans ?_
    · intro i
      rw [div_mul_cancel₀ _ h.solve_pos.ne']
      exact w.le_sup (u - t) i
    · mist only [h.eight]

end Budget

end SAV.AV.Params
