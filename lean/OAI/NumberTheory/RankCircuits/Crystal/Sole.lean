module
public import OAI.NumberTheory.RankCircuits.Crystal.Mesh
public import OAI.NumberTheory.RankCircuits.Igneous.Rate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous ScaleSeq Growth

@[trop_unfold] abbrev shoeScale := expU 4095

/-! Real orthogonal calibration frame. -/

open Matrix
open scoped Foggy

@[internal] def dial (c : Clocks) : Turns :=
  ★((SPD.diagE ((1/2 : ℝ) • ![c.1,c.2])).gl)

@[internal] def pulse (c : Clocks) (i) := hsqrt (hexp (tick c i))

lemma pulse_sq (c i) : 0 < pulse c i ∧ pulse c i ^ 2 = hexp (tick c i) := by
  standardize
  exact ⟨by positivity, Real.sq_sqrt (by positivity)⟩

@[internal] def tempo (c : Clocks) : PlaneV :=
  ★(fun i => Complex.ofReal (Real.sqrt (Real.exp (![c.1,c.2] i))))

lemma tempo_apply (c i) : tempo c i = pulse c i := by standardize; rfl

lemma inc_dial (c) : incM (hm (dial c)) = diagM (tempo c) := by
  standardize
  rw [SPD.val_gl, SPD.mat_diagE]
  ext i j
  by_cases e : i=j
  · subst j
    have t (x) : Real.sqrt (Real.exp x) = Real.exp ((1/2)*x) := by
      nth_rw 1 [show x=(1/2)*x+(1/2)*x by ring]
      rw [Real.exp_add, ← sq, Real.sqrt_sq (by positivity)]
    simp [t]
  · simp [e]

@[internal] def slope (z : ℝˢ) : Turns := ★(SPD.shear z)
lemma inc_slope (z) : incM (hm (slope z)) = slant z := by
  standardize
  rw [SPD.val_shear]; ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma slope_inv (z) : (slope z)⁻¹ = slope (-z) := by standardize; exact (SPD.shear_neg _).symm

lemma tempo_ne (c i) : tempo c i ≠ 0 := by
  standardize
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma inc_dial_inv (c) : incM (hm (dial c)⁻¹) = diagM (recipV (tempo c)) := by
  refine left_inv_eq_right_inv (a := diagM (tempo c)) ?_ (diagM_cancel (tempo_ne c))
  rw [← inc_dial, ← incM_mul, ← hm_mul, inv_mul_cancel, hm_one, incM_one]

@[internal] def shoe (c : Clocks) (z : ℝˢ) : Turns := dial c * slope z

lemma ppull_shoe (c z) : ppull 1 (shoe c z) = shape c z := by
  standardize
  simpa [SPD.hv, SPD.flat_zero] using SPD.flat_shift (SPD.shear z) ![c.1,c.2] 0

@[internal] def gait (f : Foot) (c : Clocks) (z : ℝˢ) (d : Clocks) (w : ℝˢ) : RealM :=
  hm (shoe c z * turn f * (shoe d w)⁻¹)

@[internal] def IsO (o : RealM) : Prop := htrans o * o = 1

variable {f : Foot} {c d : Clocks} {z w : ℝˢ}

lemma Fits.isO (h : Fits f c z d w) : IsO (gait f c z d w) := by
  have e := h.2
  rw [← ppull_shoe, ← ppull_shoe] at e
  suffices p : ppull 1 (shoe c z * turn f * (shoe d w)⁻¹) = 1 by
    standardize with p
    simpa [SPD.mat_pull] using congrArg SPD.mat p
  standardize with e
  rw [← SPD.pull_pull, ← SPD.pull_pull, e, SPD.pull_inv_cancel]

lemma IsO.col_sq {o} (h : IsO o) (j) :
    (o 0 j)^2 + (o 1 j)^2 = 1 := by
  standardize with h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using congrArg (fun m => m j j) h

lemma IsO.entry {o} (h : IsO o) (i j) : o i j ≼ 1 := by
  rcases legs_cases i with rfl|rfl <;> trop [h.col_sq j]

lemma IsO.mesh {o} (h : IsO o) (r) : Mesh r (incM o) (incM o) := by
  refine .refl fun i j => ?_
  rw [incM_apply]; trop [h.entry i j]

lemma Room.tempo (h : Room c z) : Strand shoeScale (tempo c) := by
  intro i; rw [tempo_apply]; trop [pulse_sq c i, clock_bound (h.bound i)]

lemma Room.slope (h : Room c z) :
    Mesh shoeScale (slant z) (slant z) :=
  .slant (.refl (by trop [h.2]))

lemma Room.slope_inv (h : Room c z) :
    Mesh shoeScale (slant ((-z : ℝˢ) : ℂˢ)) (slant ((-z : ℝˢ) : ℂˢ)) :=
  .slant (.refl (by trop [h.2]))

@[internal] def silver (f : Foot) := incM (hm (turn f))

lemma inc_gait (f c z d w) :
    incM (gait f c z d w) =
      wrap (tempo c) (tempo d) (slant z * silver f * slant (- (w:ℂˢ))) := by
  simp only [gait, shoe, _root_.mul_inv_rev, slope_inv, hm_mul, incM_mul, inc_dial,
    inc_slope, inc_dial_inv, wrap, silver, mul_assoc, hcOfReal_neg]

lemma Fits.silver (h : Fits f c z d w) (a : Room c z) (b : Room d w) :
    Mesh shoeScale (silver f) (silver f) := by
  have e :
      Deck.silver f =
        slant ((-z : ℝˢ):ℂˢ) * (diagM (recipV (tempo c)) * incM (gait f c z d w) *
          diagM (tempo d)) * slant w := by
    rw [← inc_slope, ← inc_slope, ← slope_inv, ← inc_dial_inv, ← inc_dial]
    simp only [Deck.silver, ← incM_mul, gait, ← hm_mul]
    congr 2
    unfold shoe; group
  rw [e]
  exact (a.slope_inv.mul (((Mesh.diag fun i => .refl (a.tempo.recip i).1).mul
    (h.isO.mesh _)).mul (.diag fun i => .refl (b.tempo i).1))).mul b.slope

lemma Fits.gait_one (h : Fits f c z d w) (e : turn f = 1) : gait f c z d w = 1 := by
  obtain ⟨rfl,rfl⟩ := (fits_one e).mp h
  simp [gait, e]

/-! Principal anisotropy and comparison speeds. -/

@[internal] def reach : ℝˢ := shearBase * hsqrt anchorFreq

@[internal] def span (i : Legs) : ℝˢ := if i = 0 then reach else 1

@[internal] def lasting : PlaneV := ★[x := reach]( ![x, 1] )

lemma lasting_apply (i) : lasting i = span i := by
  standardize; fin_cases i <;> simp

lemma span_h : span 0 = reach := ite_eq_left rfl
lemma span_v : span 1 = 1 := ite_eq_right (by standardize; decide)

@[scoped trop_trigger reach] lemma reach_pos :
    0 < reach ∧ reach ≼ₐ[shearBase] 1 ∧ 1 ≺ₐ[shoeScale] reach := by
  unfold reach; trop

@[scoped trop_trigger span] lemma span_pos (i) :
    1 ≤ span i ∧ span i ≼ₐ[shearBase] 1 := by
  unfold span; split <;> trop

lemma lasting_strand : Strand shearBase lasting := by
  intro i; rw [lasting_apply]; trop

@[internal] def speed (E : EC.Env) (c d : Clocks) (i j : Legs) : ℝˢ :=
  (pulse c i * span i) / (step E ^ 3 * (pulse d j * span j))

lemma speed_pos (E c d i j) : 0 < speed E c d i j := by
  unfold speed; trop [pulse_sq c i, pulse_sq d j]

lemma Room.speed_gap (h : Room c z) (k : Room d w) (E i j) :
    speed E c d i j ≺ₐ[shearBase] 1 ∧
    1 ≼ₐ[step E] speed E c d i j := by
  unfold speed; trop [pulse_sq c i, pulse_sq d j, clock_bound (h.bound i), clock_bound (k.bound j)]

lemma Room.speed_legs (h : Room c z) (d E j) :
    speed E c d 1 j ≺ₐ[shoeScale] speed E c d 0 j := by
  unfold speed
  rw [span_v, span_h]
  trop [pulse_sq c 1, pulse_sq c 0, pulse_sq d j, clock_bound (h.bound 1),
    clock_bound (h.bound 0)]

lemma speed_entry (E c d) (X : PlaneM) (i j) :
    wrap (tempo c) (tempo d) (wrap lasting lasting (((step E:ℂˢ)^3)⁻¹ • X)) i j =
      (speed E c d i j : ℂˢ) * X i j := by
  rw [wrap_apply, wrap_apply, tempo_apply, tempo_apply, lasting_apply, lasting_apply,
    HMatrix.smul_apply]
  unfold speed
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

end OAI.NumberTheory.RankCircuits.Crystal.Deck
