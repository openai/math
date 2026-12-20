module

public import OAI.NumberTheory.ShaAV.Disc.Estimates
public import OAI.NumberTheory.ShaAV.Disc.Eval
public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Translation

We use the standard addition polynomials to prove analyticity in a translated
disc. For a peak coordinate on the translating point, we use the same
coordinate on its sum and difference with the varying point. The corresponding
entry of the addition polynomial matrix starts at 1, allowing us to invert.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params

variable {X : AV}

private noncomputable def entry (p : X.Params) (w : World)
    (x : X) (i j : X.ι) (t : Fin X.g → ℂ) : ℂ :=
  (X.addPoly j i).eval (fun k =>
    X.aff x i (ofLex k).1 * X.aff (p.disc w t) X.den (ofLex k).2)

variable [X.Standard] {p : X.Params} {w : World}
  {x : X} {i : X.ι} {t : Fin X.g → ℂ}

private lemma entry_eq (j) :
    let y := p.disc w t
    entry p w x i j t =
      ((X.coord x i * X.coord y X.den)⁻¹)^2 *
        (X.para x y * X.coord (x+y) j * X.coord (x-y) i) := by
  intro y
  rw [← X.addPoly_eval, ← (X.addPoly_homogeneous j i).eval_smul, entry]
  congr 2
  funext k
  change _ = (X.coord x i * X.coord y X.den)⁻¹ * (X.coord x (ofLex k).1 * X.coord y (ofLex k).2)
  rw [PV.aff, PV.aff, div_mul_div_comm, div_eq_inv_mul]

private lemma aff_mul_entry (he : X.coord (x + p.disc w t) i ≠ 0) (j) :
    X.aff (x + p.disc w t) i j * entry p w x i i t = entry p w x i j t := by
  rw [PV.aff, div_mul_eq_mul_div, div_eq_iff he, entry_eq, entry_eq]
  ring

namespace Ready

variable {s : p.System 0} {C : ℝ} (h : Ready s w C)
include h

private lemma entry_zero (hi : X.Peak w x i) :
    entry p w x i i 0 = 1 := by
  rw [entry_eq, h.zero, para_zero_right, add_zero, sub_zero, coord_zero_den]
  field_simp [hi.ne]

private lemma entry_bound [MetricKit] [X.Algebraic] (hi : X.Peak w x i)
    (ht : w.sup t < solveRadius C) (j) :
    w.v (entry p w x i j t) ≤ C ^ 6 := by
  refine (w.v_eval_le_of_isHomogeneous (X.addPoly_homogeneous j i)
    (sq_nonneg C) (X.addPoly_coeff_le w j i) ?_).trans ?_
  · intro k
    rw [map_mul]
    have h1 := hi.aff_le (ofLex k).1
    have h2 := (w.le_sup _ (ofLex k).2).trans (h.bound ht)
    mist only [h1, h2]
  · mist only [h.add_card j i, h.slack]

omit [X.Standard] in
private lemma analytic_entry (x : X) (i j) :
    w.Analytic (fun _ => solveRadius C) (entry p w x i j) :=
  w.analytic_eval _ (fun k => (w.analytic_const _ _).mul (h.analytic (ofLex k).2))

variable [MetricKit] [X.Algebraic]

private lemma entry_close (hi : X.Peak w x i) (t) (ht : t ∈ w.disc (fun _ => discRadius C)) :
    w.v (entry p w x i i t - 1) < w.v 1 := by
  rw [map_one, ← h.entry_zero hi]
  have ht' := w.sup_lt h.disc_pos ht
  have hl : 0 ≤ w.sup t / solveRadius C := by mist only [h.one]
  have hlip := (h.analytic_entry x i i).lipschitz
    (fun u hu => h.entry_bound hi (w.sup_lt h.solve_pos hu) i)
    (x := t) (fun k => h.relax (ht k))
    (w.zero_mem_disc (fun _ => by mist only [h.one])) hl (fun k => by
      rw [div_mul_cancel₀ _ h.solve_pos.ne', Pi.zero_apply, sub_zero]
      exact w.le_sup t k)
  mist only [ht', hlip, h.eight]

lemma add_analytic (hi : X.Peak w x i) (j) :
    w.Analytic (fun _ => discRadius C) (fun t => X.aff (x + p.disc w t) i j) := by
  have he (k) : w.Analytic (fun _ => discRadius C) (entry p w x i k) :=
    (h.analytic_entry x i k).restrict (fun _ => h.disc_le_solve)
  refine ((he j).mul ((he i).inv_near (h.entry_close hi))).congr fun u hu => ?_
  have hn := OAI.NumberTheory.RankCircuits.EC.World.ne_zero_of_v_sub_lt (h.entry_close hi u hu)
  dsimp only
  rw [← div_eq_mul_inv, div_eq_iff hn]
  exact (aff_mul_entry (h.add_ne hi (w.sup_lt h.disc_pos hu)) j).symm

end Ready

end SAV.AV.Params
