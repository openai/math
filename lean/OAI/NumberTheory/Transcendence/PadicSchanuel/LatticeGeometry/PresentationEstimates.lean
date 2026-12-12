module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.LatticeOperations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlace
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ArithmeticPresentations
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeMaps
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume

/-!
# Archimedean and local lattice estimates

A shear and restriction realize the lattice meet. Scaling by scalars of
suitable size realizes translation. Pushes preserve strips and calls under
the stated bounds. Finally, a directed gap is the real germ of a difference
of normalized generator totals, allowing a sufficiently close substitute
matrix in the push.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice ThermalPrice Matrix OAI.Analysis Filter Topology

variable {ι : Type}

/-- Insertion equation for the shear. -/
lemma shear_inr (X : Type) [Fintype X] [DecidableEq X] :
    shear X ℂ * fromRows (0 : Matrix X X ℂ) 1 = fromRows 1 1 := by
  simp [shear, fromBlocks_mul_fromRows]

lemma shear_inj (X : Type) [Fintype X] [DecidableEq X] : Inj (shear X ℂ) := by
  have h : Function.Involutive (shear X ℂ).mulVec := by
    intro v; rw [mulVec_mulVec, shear_twice, one_mulVec]
  exact h.injective

variable {R : Reg ι}

namespace PhA

variable [Sound] {W : Env ι} {x y : Floor W R} {s t : ℝ}
variable {M N : Mats R.toFrame R}
open Lat

lemma arrow_origin
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (s / W.t i) (M i)) :
    (origin W R).Arrow (shift (origin W R) s) M := by
  suffices hm : Fare W.thermalScale M s by
    simpa only [Lat.rescale_self] using Floor.arrow_origin R R (Pace.fits_of_eq rfl) hm
  intro r hr
  filter_upwards [h] with i hi
  exact le_trans hi.arch
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hr.le (W.t_pos i).le))

lemma meet (p q : Rep W R.bulk R) :
    ((p.sum q).push (R.toFrame.sum R) _ (fun i => shear_surj (R i))).fiber.lat = p.lat ⊓ q.lat := by
  rw [Rep.fiber_lat, Rep.push_lat, Rep.sum_lat,
    push_eq_pull _ _ _ (fun i => shear (R i) ℂ) _ (fun _ => shear_inj _)
      (fun _ => shear_twice _ _) (fun _ => shear_twice _ _)]
  apply eq_of_forall_le_iff
  intro z
  rw [le_pull, arrow_pull]
  simp only [shear_inr, arrow_rows, le_inf_iff]
  rfl

private lemma scalarArrow (x : Floor W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log ‖(c i : ℂ)‖) W.U (𝓝 s)) :
    x.Arrow (shift x s) (fun i => (c i : ℂ) • 1) := by
  apply Lat.Arrow.of_shift
  intro r hr
  rw [shift_shift]
  apply x.arrow_one.smul
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_of_pos_right s hr))] with i hi
  refine ⟨_, ?_, rfl⟩
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (c i).ne_zero), le_div_iff₀' (W.t_pos i)]
  exact hi

lemma scalar (x : Floor W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log ‖(c i : ℂ)‖) W.U (𝓝 s))
    (eq : ∀ i, M i = (c i : ℂ) • 1)
    (hm : ∀ i, Surj (M i)) :
    x.push R M hm = shift x s := by
  obtain rfl : M = _ := funext eq
  apply push_eq_of_inverse (N := fun i => ((c i)⁻¹ : ℂˣ).val • 1)
    (fun i => by simp [smul_smul]) (scalarArrow x c hc)
  rw [shift_arrow]
  apply scalarArrow x (fun i => (c i)⁻¹)
  simpa only [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, mul_neg] using hc.neg

lemma calls (x y : Floor W R) (hm : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push R M hm) (y.push R M hm) s = call x y s := by
  rw [call, gap, ← push_shift, ← push_sup, Lat.vol_gl, Lat.vol_gl, add_sub_add_right_eq_sub]
  rfl

lemma strip (hm : ∀ i, Surj (M i)) (inv : ∀ i, M i * N i = 1)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (t / W.t i) (M i))
    (k : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) (t / W.t i) (N i))
    (hx : Strip x (origin W R) s) :
    Strip (x.push R M hm) (origin W R) (s + t) := by
  have l : Strip (x.push R M hm) ((origin W R).push R M hm) s := by
    rwa [strip_iff, calls, calls, ← strip_iff]
  apply l.trans
  refine ⟨push_le.mpr (arrow_origin h),?_⟩
  rw [← push_shift]
  simpa only [inv] using!
    ((shift (origin W R) t).arrow_push R M hm).comp (arrow_origin k)

lemma merge_zero (x y : Floor W R) : x.merge y 0 = y :=
  le_antisymm (merge_le.mpr ⟨x.arrow_zero y, le_rfl⟩) (merge_le.mp le_rfl).2

lemma merge_close
    (hx : Strip x (origin W R) s) (hy : Strip y (origin W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) ((-t - s) / W.t i) ((N - M) i)) :
    x.merge y N = x.merge y M := by
  have hd : x.Arrow y (N - M) := by
    have a := (arrow_origin h).shift s
    rw [shift_shift, sub_add_cancel] at a
    exact (a.pre hx.1).post hy.lower
  apply eq_of_forall_ge_iff
  intro z
  rw [merge_le, merge_le]
  constructor
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [← sub_eq_add_neg, sub_sub_cancel] using e.add (hd.neg.post k), k⟩
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [sub_add_cancel] using (hd.post k).add e, k⟩

lemma gap_price (p q : Rep W R.bulk R) (hm : ∀ i, Surj (M i))
    (hx : Strip p.lat (origin W R) s) (hy : Strip q.lat (origin W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.arch 1) ((-t - s) / W.t i) ((N - M) i)) :
    gap (p.lat.push R M hm) q.lat = trim W.U (fun i =>
      ((p.pp i).merge (q.pp i) (N i)).gen.total (W.bell i) / R.bulk i -
        ((p.pp i).merge (q.pp i) 0).gen.total (W.bell i) / R.bulk i) := by
  have neg : (q.lat) = (p.merge q 0).lat := by rw [Rep.merge_lat, merge_zero]
  rw [gap, ← merge_eq_sup, ← merge_close hx hy h, ← Rep.merge_lat, neg,
    Rep.vol_lat, Rep.vol_lat, Rep.vol, Rep.vol, ← trim_sub]
  congr 1
  funext i
  change ((p.pp i).merge (q.pp i) (N i)).total _ / _ -
    ((p.pp i).merge (q.pp i) 0).total _ / _ = _
  rw [← sub_div, ← sub_div]
  simp only [PP.merge, PP.total, PP.push_cond, sub_sub_sub_cancel_right]

end PhA

namespace PhP

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
variable [HasFullValueGroup]
variable [ValuedLatticeLaws] {W : ValuedEnvironment ι} {x y : ValuedRegisterLattice W R} {s t : ℝ}
variable {M N : Mats R.toFrame R}
open ValuedLattice

lemma arrow_origin
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (s / W.t i) (M i)) :
    (originₚ W R).Arrow (shift (originₚ W R) s) M := by
  let c (i : ι) : ℂ := HasFullValueGroup.exp (s / W.t i)
  let B : Mats R.toFrame R := fun i => (c i)⁻¹ • M i
  have lit : (ValuedPresentation.origin W R).Lit (ValuedPresentation.origin W R) B := by
    refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
    filter_upwards [h] with i hi
    have hb : matrixMaxNorm (B i) ≤ 1 := by
      unfold B c
      rw [matrixMaxNorm_smul, map_inv₀, HasFullValueGroup.ν_exp, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      exact (entrywiseNormBound_iff ..).mp ⟨(Real.exp_pos _).le,hi⟩
    exact ⟨B i, ValuedColumnCost.atom _ _ hb, PP.wire_action ..⟩
  apply lit.lat_arrow.smul
  exact .of_forall fun i => ⟨c i, (HasFullValueGroup.ν_exp _).le, (smul_inv_smul₀ (HasFullValueGroup.exp_ne_zero _) _).symm⟩

lemma meet (p q : ValuedPresentation W R.bulk R) :
    ((p.sum q).push (R.toFrame.sum R) _ (fun i => shear_surj (R i))).fiber.lat = p.lat ⊓ q.lat := by
  rw [ValuedPresentation.fiber_lat, ValuedPresentation.push_lat, ValuedPresentation.sum_lat,
    push_eq_pull _ _ _ (fun i => shear (R i) ℂ) _ (fun _ => shear_inj _)
      (fun _ => shear_twice _ _) (fun _ => shear_twice _ _)]
  apply eq_of_forall_le_iff
  intro z
  rw [le_pull, arrow_pull]
  simp only [shear_inr, arrow_rows, le_inf_iff]
  rfl

private lemma scalarArrow (x : ValuedRegisterLattice W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log (ν (c i : ℂ))) W.U (𝓝 s)) :
    x.Arrow (shift x s) (fun i => (c i : ℂ) • 1) := by
  apply ValuedLattice.Arrow.of_shift
  intro r hr
  rw [shift_shift]
  apply x.arrow_one.smul
  filter_upwards [hc.eventually (ge_mem_nhds (lt_add_of_pos_right s hr))] with i hi
  refine ⟨_, ?_, rfl⟩
  rw [← Real.log_le_iff_le_exp (ν.pos (c i).ne_zero), le_div_iff₀' (W.t_pos i)]
  exact hi

lemma scalar (x : ValuedRegisterLattice W R) (c : ι → ℂˣ)
    (hc : Tendsto (fun i => W.t i * Real.log (ν (c i : ℂ))) W.U (𝓝 s))
    (eq : ∀ i, M i = (c i : ℂ) • 1)
    (hm : ∀ i, Surj (M i)) :
    x.push R M hm = shift x s := by
  obtain rfl : M = _ := funext eq
  apply push_eq_of_inverse (N := fun i => ((c i)⁻¹ : ℂˣ).val • 1)
    (fun i => by simp [smul_smul]) (scalarArrow x c hc)
  rw [shift_arrow]
  apply scalarArrow x (fun i => (c i)⁻¹)
  simpa only [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv, mul_neg] using hc.neg

lemma calls (x y : ValuedRegisterLattice W R) (hm : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push R M hm) (y.push R M hm) s = call x y s := by
  rw [call, gap, ← push_shift, ← push_sup, ValuedLattice.vol_gl, ValuedLattice.vol_gl, add_sub_add_right_eq_sub]
  rfl

lemma strip (hm : ∀ i, Surj (M i)) (inv : ∀ i, M i * N i = 1)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (t / W.t i) (M i))
    (k : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) (t / W.t i) (N i))
    (hx : Strip x (originₚ W R) s) :
    Strip (x.push R M hm) (originₚ W R) (s + t) := by
  have l : Strip (x.push R M hm) ((originₚ W R).push R M hm) s := by
    rwa [strip_iff, calls, calls, ← strip_iff]
  apply l.trans
  refine ⟨push_le.mpr (arrow_origin h),?_⟩
  rw [← push_shift]
  simpa only [inv] using!
    ((shift (originₚ W R) t).arrow_push R M hm).comp (arrow_origin k)

lemma merge_zero (x y : ValuedRegisterLattice W R) : x.merge y 0 = y :=
  le_antisymm (merge_le.mpr ⟨x.arrow_zero y, le_rfl⟩) (merge_le.mp le_rfl).2

lemma merge_close
    (hx : Strip x (originₚ W R) s) (hy : Strip y (originₚ W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) ((-t - s) / W.t i) ((N - M) i)) :
    x.merge y N = x.merge y M := by
  have hd : x.Arrow y (N - M) := by
    have a := (arrow_origin h).shift s
    rw [shift_shift, sub_add_cancel] at a
    exact (a.pre hx.1).post hy.lower
  apply eq_of_forall_ge_iff
  intro z
  rw [merge_le, merge_le]
  constructor
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [← sub_eq_add_neg, sub_sub_cancel] using e.add (hd.neg.post k), k⟩
  · rintro ⟨e,k⟩
    exact ⟨by simpa only [sub_add_cancel] using (hd.post k).add e, k⟩

lemma gap_price (p q : ValuedPresentation W R.bulk R) (hm : ∀ i, Surj (M i))
    (hx : Strip p.lat (originₚ W R) s) (hy : Strip q.lat (originₚ W R) t)
    (h : ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin LocalWeights.valuationPlace) ((-t - s) / W.t i) ((N - M) i)) :
    gap (p.lat.push R M hm) q.lat = trim W.U (fun i =>
      ((p.pp i).merge (q.pp i) (N i)).gen.totalₚ (W.bell i) / R.bulk i -
        ((p.pp i).merge (q.pp i) 0).gen.totalₚ (W.bell i) / R.bulk i) := by
  have neg : (q.lat) = (p.merge q 0).lat := by rw [ValuedPresentation.merge_lat, merge_zero]
  rw [gap, ← merge_eq_sup, ← merge_close hx hy h, ← ValuedPresentation.merge_lat, neg,
    ValuedPresentation.vol_lat, ValuedPresentation.vol_lat, ValuedPresentation.vol, ValuedPresentation.vol, ← trim_sub]
  congr 1
  funext i
  change ((p.pp i).merge (q.pp i) (N i)).totalₚ _ / _ -
    ((p.pp i).merge (q.pp i) 0).totalₚ _ / _ = _
  rw [← sub_div, ← sub_div]
  simp only [PP.merge, PP.totalₚ, PP.push_cond, sub_sub_sub_cancel_right]

end PhP

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry
