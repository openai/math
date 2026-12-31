module

public import OAI.Analysis.Langlands.PSquare.SquareHilbert
public import OAI.NumberTheory.Langlands.RatPSD.Lift
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Contractive extension of a seminorm from the square over the rationals. -/

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open Analysis.Langlands

open UniformSpace

-- Need complete *real* targets for projective extension; a complete ℚ-space will do.
section Real
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℚ E] [CompleteSpace E]

private theorem canReal : Nonempty (NormedSpace ℝ E) := by
  have hu : IsUniformInducing (Rat.castHom ℝ) :=
    Isometry.isUniformInducing (fun _ _ => rfl)
  have hd : DenseRange (Rat.castHom ℝ) := Rat.denseRange_cast
  have hf : UniformContinuous (algebraMap ℚ (E →L[ℚ] E)) := by
    exact (ContinuousLinearMap.id ℚ ℚ |>.smulRight (ContinuousLinearMap.id ℚ E)).uniformContinuous
  let f := IsDenseInducing.extendRingHom hu hd hf
  have cont : Continuous f := (uniformContinuous_uniformly_extend hu hd hf).continuous
  let := Module.compHom E (ContinuousLinearMap.toLinearMapRingHom.comp f)
  refine ⟨⟨fun x y => ?_⟩⟩
  change ‖f x y‖ ≤ _
  refine hd.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro r
  rw [show f ((Rat.castHom ℝ) _) = _ from (hu.isDenseInducing hd).extend_eq hf.continuous r]
  exact norm_smul_le r y

end Real

variable {E : Type} [AddCommGroup E] [Module ℚ E] (q : RatPSD E)

-- Polarization.
private theorem mul_le (p : Seminorm ℚ (Square ℚ E))
    (h : ∀ x, p (Square.sq ℚ x) ≤ q x) (x y : E) :
    p (Square.mul ℚ x y) ≤ q.norm x * q.norm y := by
  have base (x y : E) : 2 * p (Square.mul ℚ x y) ≤ q x + q y := by
    have l := (map_sub_le_add p _ _).trans (add_le_add (h (y+x)) (h (y+ -x)))
    rw [Square.sq_sub_sq, show y+x - (y+ -x) = (2 : ℚ) • x by rw [two_smul]; abel,
      show y+x + (y+ -x) = (2 : ℚ) • y by rw [two_smul]; abel, map_smul,
      map_smul (Square.mul ℚ), LinearMap.smul_apply, map_smul_eq_mul, map_smul_eq_mul, q.add,
      q.add, show q (-x) = q x by simpa using (q.smul (-1) x), map_neg] at l
    rw [show ‖(2:ℚ)‖ = 2 by change |((2:ℚ):ℝ)| = _; norm_num] at l
    linarith
  have test (s : ℝ) : 0 ≤ q x * (s*s) + (-2*p (Square.mul ℚ x y))*s + q y := by
    refine Rat.denseRange_cast.induction_on s (isClosed_le continuous_const (by fun_prop)) ?_
    intro t
    have b := base (t • x) y
    rw [map_smul, LinearMap.smul_apply, map_smul_eq_mul, q.smul] at b
    linarith [mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ ‖t‖ from le_abs_self _)
      (apply_nonneg p (Square.mul ℚ x y))]
  have d := discrim_le_zero test
  unfold discrim at d
  rw [RatPSD.norm, RatPSD.norm, ← Real.sqrt_mul (q.nonneg x)]
  exact Real.le_sqrt_of_sq_le (by linarith)

variable [Quarter E]

public noncomputable abbrev intoSquare : Square ℚ E →ₗ[ℚ] PSquare ℝ q.H :=
  Square.mapP_rat ℝ q.of.toAddMonoidHom

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

-- Extend a bounded map as a bounded bilinear form.
private theorem from_add (f : Square ℚ E →+ F)
    (h : ∀ x y, ‖f (Square.mul ℚ x y)‖ ≤ q.norm x * q.norm y) :
    ∃ p : Seminorm ℝ (PSquare ℝ q.H),
      (∀ z, p z ≤ ‖z‖) ∧ ∀ x, p (intoSquare q x) = ‖f x‖ := by
  let row (x) := f.comp ((Square.mul ℚ) x).toAddMonoidHom
  let g (x : E) := q.lift (row x)
  have apply (x y) : g x (q.of y) = f (Square.mul ℚ x y) :=
    q.lift_of (f := row x) (h x) y
  have norm (x) : ‖g x‖ ≤ q.norm x :=
    q.norm_lift_le (f := row x) (Real.sqrt_nonneg _) (h x)
  let G : E →+ (q.H →L[ℝ] F) :=
    { toFun := g
      map_zero' := ContinuousLinearMap.ext fun z =>
        q.denseRange_of.induction_on z (isClosed_eq (by fun_prop) (by fun_prop))
          fun y => by simp [apply]
      map_add' := fun _ _ => ContinuousLinearMap.ext fun z =>
        q.denseRange_of.induction_on z (isClosed_eq (by fun_prop) (by fun_prop))
          fun y => by simp [apply] }
  have ng (x) : ‖G x‖ ≤ 1 * q.norm x := (norm x).trans_eq (one_mul _).symm
  let L := PSquare.lift (q.lift G)
  have nl : ‖L‖ ≤ 1 := (PSquare.norm_lift_le _).trans (q.norm_lift_le zero_le_one ng)
  have pair (x y) : q.lift G (q.of.toAddMonoidHom x) (q.of.toAddMonoidHom y) = f (Square.mul ℚ x y) := by
    change q.lift G (q.of x) (q.of y) = _
    rw [q.lift_of ng]
    exact apply ..
  have agrees (x) : L (intoSquare q x) = f x := by
    induction x using Square.induction_on with
    | zero => simp
    | add _ _ ih jh => rw [map_add, map_add, map_add, ih, jh]
    | mul x y =>
      unfold L intoSquare
      rw [Square.mapP_rat_mul, PSquare.lift_mul', pair, pair, Square.mul_comm ℚ y x,
        ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  refine ⟨(normSeminorm ℝ F).comp L.toLinearMap, fun x => ?_, fun x => congrArg _ (agrees x)⟩
  exact (L.le_opNorm_of_le (le_refl ‖x‖)).trans (mul_le_of_le_one_left (norm_nonneg _) nl)

end

public theorem extend (p : Seminorm ℚ (Square ℚ E))
    (h : ∀ x, p (Square.sq ℚ x) ≤ q x) :
    ∃ b : Seminorm ℝ (PSquare ℝ q.H),
      (∀ z, b z ≤ ‖z‖) ∧ ∀ x, b (intoSquare q x) = p x := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let : NormedSpace ℚ (Square ℚ E) := ⟨fun x y => le_of_eq (p.smul' x y)⟩
  let f : Square ℚ E →+ Completion (Square ℚ E) := Completion.toCompl
  have eq (x) : ‖f x‖ = p x := Completion.norm_coe _
  obtain ⟨_⟩ := canReal (Completion (Square ℚ E))
  simpa only [eq] using from_add q f (fun x y => by rw [eq]; exact mul_le q p h x y)

public theorem intoSquare_mul (x y : E) :
    intoSquare q (Square.mul ℚ x y) = PSquare.mul ℝ (q.of x) (q.of y) := Square.mapP_rat_mul ..

public theorem intoSquare_dense : DenseRange (intoSquare q) := by
  intro t
  induction t with
  | closed => exact isClosed_closure
  | mul x y =>
    refine q.denseRange_of.induction_on₂ (isClosed_closure.preimage
      (((PSquare.mul ℝ).continuous.comp continuous_fst).clm_apply continuous_snd)) ?_ x y
    exact fun u v => subset_closure ⟨_, intoSquare_mul _ u v⟩
  | add _ _ hx hy =>
    exact (LinearMap.range (intoSquare q)).topologicalClosure.add_mem hx hy

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
