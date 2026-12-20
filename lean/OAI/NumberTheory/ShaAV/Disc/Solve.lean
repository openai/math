module

public import OAI.NumberTheory.ShaAV.Disc.Reversion
public import OAI.NumberTheory.ShaAV.Disc.Formal
public import OAI.NumberTheory.ShaAV.Disc.Budget
public import OAI.NumberTheory.ShaAV.Disc.Eval

/-!
# Solving at a budget

The formal expression for the displacement in terms of reversion gives
a radius of convergence and bound immediately. Evaluating the reversion
identity shows that the arc recovers all nearby points.
-/

public section

open MvPowerSeries
open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params.Budget

variable {X : AV} {p : X.Params} {x : X} {s : p.System x} {w : World}
  {C : ℝ} (h : Budget s w C)
include h

lemma gauss_Q_one (j) : w.Gauss (fun _ => 1) (s.Q j) (C ^ 2) := by
  refine (w.hasSeries_poly _ _).gauss fun z hz => ?_
  refine (w.v_eval_le _ le_rfl (h.q j) (fun k => (hz k).le)).trans ?_
  rw [one_pow]
  mist only [h.one, h.qcard j]

lemma gauss_rev (j) :
    w.Gauss (fun _ => (C ^ 3)⁻¹) (revert s.Q j) 1 := by
  refine (w.gauss_revert s.unipotent_Q zero_lt_one ?_ h.gauss_Q_one ?_ ?_ j).mono ?_ <;>
    mist only [h.one, h.eight]

lemma gauss_Q (j) : w.Gauss (fun _ => solveRadius C) (s.Q j) (C ^ 3)⁻¹ := by
  have h' := (h.gauss_Q_one j).shrink (s.unipotent_Q.cc j)
    h.solve_pos (by mist only [h.one])
  simp only [mul_one] at h'
  exact h'.mono (by mist only [h.one])

omit h in
lemma hasSeries_L (s : p.System x) (w : World) (r : Fin X.g → ℝ) (j) :
    w.HasSeries r (fun t => ∑ a, s.A j a * t a) (s.L j) :=
  w.hasSeries_sum _ fun a _ => (w.hasSeries_C _ _).mul (w.hasSeries_X r a)

lemma gauss_L (j) : w.Gauss (fun _ => solveRadius C) (s.L j) (C ^ 3)⁻¹ := by
  refine (hasSeries_L s w _ j).gauss fun t ht => ?_
  refine (w.v_sum _ _ (mul_nonneg h.pos.le h.solve_pos.le) ?_).trans ?_
  · exact fun a _ => by mist only [h.A j a, ht a]
  · rw [Finset.card_univ]
    mist only [h.one, h.g]

variable [SmoothKit]

lemma gauss_disp (j) : w.Gauss (fun _ => solveRadius C) (p.disp x j) 1 := by
  rw [s.disp_eq h.reg]
  exact (h.gauss_rev j).subst h.gauss_L (fun _ => by mist only [h.one]) s.L_cc

lemma gauss_aff (j) : w.Gauss (fun _ => solveRadius C) ((p.arc x).aff X.den j) (C ^ 2) := by
  rw [arc_aff_eq]
  refine ((h.gauss_disp j).add (w.gauss_C ..)).mono ?_
  mist only [h.one, h.two, h.aff j]

lemma sum_aff {y : X} (hy : X.coord y X.den ≠ 0)
    (hz : X.aff y X.den - X.aff x X.den ∈ w.disc (fun _ => solveRadius C))
    (ht : p.eval y - p.eval x ∈ w.disc (fun _ => solveRadius C))
    (j) :
    w.sum ((p.arc x).aff X.den j) (p.eval y - p.eval x) = X.aff y X.den j := by
  let z := X.aff y X.den - X.aff x X.den
  let t := p.eval y - p.eval x
  have he : (fun i => w.sum (s.Q i) z) = (fun i => w.sum (s.L i) t) := by
    funext i
    unfold System.Q
    rw [w.sum_poly, (hasSeries_L s w _ _).sum_eq ht]
    exact s.eqn i y hy
  have hr : ∀ _ : X.ι, 0 < (C ^ 3)⁻¹ := fun _ => by mist only [h.one]
  rw [arc_aff_eq, (h.gauss_disp j).converges.sum_add (w.converges_C _ _) ht, w.sum_C,
    s.disp_eq h.reg, (h.gauss_rev j).sum_subst h.gauss_L hr s.L_cc ht,
    ← he, ← (h.gauss_rev j).sum_subst h.gauss_Q hr s.unipotent_Q.cc hz,
    s.unipotent_Q.subst_revert_right, w.sum_X, Pi.sub_apply, sub_add_cancel]

lemma gauss_coord (j) :
    w.Gauss (fun _ => discRadius C) ((p.arc x).coord j) (discRadius C)⁻¹ := by
  have hn : X.coord (p.arc x).base X.den ≠ 0 := by simpa using h.reg.1
  let F := (p.arc x).aff X.den (X.lead x)
  have hc : constantCoeff F = (X.coord x X.den)⁻¹ := by
    rw [arc_aff_cc, PV.aff, X.coord_lead, one_div]
  have hid : (p.arc x).coord X.den = F⁻¹ := by
    refine left_inv_eq_right_inv ?_ (MvPowerSeries.mul_inv_cancel F
      (hc.symm ▸ inv_ne_zero h.reg.1))
    rw [mul_comm, (p.arc x).aff_mul_coord hn]
    simpa using (p.arc x).norm
  have hd : w.Gauss (fun _ => discRadius C) (F - MvPowerSeries.C (constantCoeff F))
      (C ^ 2)⁻¹ := by
    rw [arc_aff_cc]
    have hd := (h.gauss_disp (X.lead x)).shrink (p.disp_cc x _)
      (div_pos h.disc_pos h.solve_pos) (by mist only [h.one])
    simp only [div_mul_cancel₀ _ h.solve_pos.ne'] at hd
    exact hd.mono (by mist only [h.one])
  have hi := hd.inv_loss (by mist only [h.one])
    (by rw [hc, map_inv₀]; mist only [w.v.pos h.reg.1, h.den, h.one, h.two])
  rw [← (p.arc x).aff_mul_coord hn j, hid]
  refine (((h.gauss_aff j).restrict (fun _ => h.disc_le_solve)).mul hi).mono ?_
  mist only [h.one]

end SAV.AV.Params.Budget
