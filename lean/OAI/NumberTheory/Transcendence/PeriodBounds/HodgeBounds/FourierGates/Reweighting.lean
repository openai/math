module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CircleBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.OperatorBounds
import OAI.NumberTheory.Transcendence.Schanuel.Disk.HolomorphicFamilies

/-!
# Centered window reweightings

Center a rack diagonal before acting: it's now a gate (bounded with
unit-norm determinant); the entire volume tax is just the subsequent shift.
And crucially the bounds on copies recover the *centered* width.

Uses/adapts CaliperProof (here we work centered from the start),
SpinGlassProof and MatrixIso bounds. Cf. Supply.RowsProof for
centered row actions (same isometry/vol arguments; here no SupportedAction needed).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CircleBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice Filter Topology Matrix Disk
open scoped Matrix.Norms.L2Operator Kronecker

private def dark (n : ℕ) (u : ℝ) := u * (n - (1:ℝ))/2

private def rot (n : ℕ) (u : ℝ) (z : ℂ) (j : Fin n) : ℂ :=
  Real.exp (-dark n u) * z⁻¹ ^ j.val

private lemma dark_entry {n : ℕ} {u : ℝ} {z : ℂ}
    (hu : 0 ≤ u) (hz : ‖z‖ = Real.exp (-u)) :
    let r := rot n u z
    let d := Real.exp (dark n u)
    diagonal r * diagonal r⁻¹ = 1 ∧
      ‖diagonal r‖ ≤ d ∧ ‖diagonal r⁻¹‖ ≤ d ∧ ‖(diagonal r).det‖ = 1 := by
  intro r d
  have norm (j : Fin n) : ‖r j‖ = Real.exp (-dark n u + j.val * u) := by
    dsimp [r, rot]
    rw [norm_mul, norm_pow, norm_inv, hz, Real.exp_add, Real.exp_nat_mul]
    simp [Real.exp_neg]
  have twin (j) : ‖r j‖ * ‖r j.rev‖ = 1 := by
    have e : (j.val : ℝ) + j.rev.val + 1 = n := by
      norm_cast; rw [Fin.val_rev]; omega
    rw [norm, norm, ← Real.exp_add, Real.exp_eq_one_iff]
    unfold dark; linear_combination u * e
  have nz (j) : r j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm]; positivity)
  have bd (j) : ‖r j‖ ≤ d := by
    have : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    rw [norm]
    apply Real.exp_le_exp.mpr
    unfold dark
    linarith [mul_le_mul_of_nonneg_left this hu]
  have h : 0 ≤ d := (Real.exp_pos _).le
  simp only [diagonal_mul_diagonal, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg h]
  refine ⟨by simp [nz], bd, fun j => ?_, ?_⟩
  · rw [Pi.inv_apply, norm_inv, inv_eq_of_mul_eq_one_right (twin j)]
    apply bd
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [det_diagonal, norm_prod, sq]
    nth_rw 2 [← Equiv.prod_comp Fin.revPerm (fun j => ‖r j‖)]
    rw [← Finset.prod_mul_distrib]
    simpa using Finset.prod_eq_one (s := Finset.univ) (fun j _ => twin j)

open Pitch.Stock

variable [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock}
variable {A X : Safe F.C.mood} {w : Board ι} {u q : ℝ} {z : ι → ℂ}

private theorem gate_bends (d : AdmissibleGate A A) (t : s.Tray) (x : Hall F.C (A ◇ X ◇ t.reg)) :
    (table F.C c.l).gate (d ⨷ idG) (s.bends t x) =
      s.bends t (run (d ⨷ idG) x) := by
  rw [bends, bends, place, place, Whole.gate_place]
  congr 1
  circuit

private theorem swath (d : AdmissibleGate A A)
    (h : BoundedSurj F.W.thermalScale A A d.mat q) (x : s.P X) :
    Strip ((table F.C c.l).gate (d ⨷ idG) (s.copies A x)) (s.copies A x) q := by
  refine Whole.induction F.C c.l ?_ ?_ x
  · simp only [strip_iff]
    refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const) <;> fun_prop
  intro t y
  change Strip ((table F.C c.l).gate (d ⨷ idG) (s.copies A (s.place _ _))) (s.copies _ (s.place _ _)) _
  rw [copies_place, gate_bends, run_par, run_id, (bills_bends t).strip_iff,
    LatticeAction.strip_pack_right, strip_iff, ← Zone.call_toCell, ← Zone.call_toCell,
    ← strip_iff, Zone.toCell_run, Zone.toCell_hallO]
  rw [(Cell.pushes_run _ _).unique (h.pushes (Y := A.post) (cellO F.W A.post))]
  exact h.strip_origin

public structure Bright (z : ι → ℂ) (q : ℝ) (B : Point w s X → Point w s X) : Prop
    extends Lens w z q B where
  bounds (x : Point w s X) (D : s.P X) {a : ℝ} :
    Strip x (s.copies _ D) a →
      shift (s.copies _ D) (-a) ≤ B x ∧ B x ≤ shift (s.copies _ D) (a+q)

private lemma lit {e : ι → ℂ} (d : AdmissibleGate (w.Rack F) (w.Rack F))
    (hf : BoundedSurj F.W.thermalScale _ _ d.mat (q/2)) (hq : 0 ≤ q)
    (he : Tendsto (fun i => (e i).re) F.b.U (𝓝 (q/2)))
    (z : ι → ℂ)
    (rel : ∀ i, Complex.exp (e i / F.W.t i) • d.mat i = localDiag (w.m i) (z i)⁻¹) :
    ∃ B : Point w s X → Point w s X, Bright z q B := by
  let T := table F.C c.l
  let g (x : Point w s X) := T.gate (d ⨷ idG) x
  refine ⟨fun x => shift (g x) (q/2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Isometry.of_dist_eq fun x y =>
      (dist_shift ..).trans ((T.gate_iso _).dist_eq x y)
  · intro x
    rw [vol_shift, show vol (g x) = vol x from (T.bills_gate _).price_zero x]
  · intro y
    rw [dist_comm]
    refine (dist_triangle _ (g (s.copies _ y)) _).trans ?_
    rw [dist_shift_self, abs_of_nonneg (by positivity)]
    exact (add_le_add_right (swath d hf y).dist_le _).trans_eq (by ring)
  · intro t x
    unfold g T
    rw [gate_bends, ← (bills_bends t).lift_shift]
    refine ⟨_, rfl, ?_⟩
    rw [Zone.toCell_shift, Zone.toCell_run]
    refine ((Cell.pushes_run _ _).trans (Disk.Ribbon.pushes_shift _ he)).congr fun i => ?_
    rw [smul_mul, Matrix.one_mul, ← rel i, smul_kronecker]
  · intro x D a h
    have h' : Strip (g x) (g (s.copies _ D)) a := (T.bills_gate _).strip_iff.mpr h
    have k := h'.trans (swath d hf D)
    constructor
    · rw [show -a = -(a+q/2)+q/2 by ring, ← shift_shift]
      exact shift_mono_left _ k.lower
    · rw [show a+q = (a+q/2)+q/2 by ring, ← shift_shift]
      exact shift_mono_left _ k.1

public theorem focus (hu : 0 ≤ u) (hz : ∀ i, ‖z i‖ = Real.exp (-u)) (hq : 0 ≤ q)
    (hl : Tendsto (fun i => F.b.t i * (w.m i - (1:ℝ))*u) F.b.U (𝓝 q)) :
    ∃ B : Point w s X → Point w s X, Bright z q B := by
  let a i := F.W.t i * dark (w.m i) u
  have ha : Tendsto a F.b.U (𝓝 (q/2)) :=
    (hl.div_const 2).congr fun i => by
      dsimp [a, dark]
      rw [show F.W.t i = F.b.t i from rfl]
      ring
  let r i := rot (w.m i) u (z i)
  let M i := diagonal (r i)
  let N i := diagonal (r i)⁻¹
  have g i := dark_entry (n := w.m i) hu (hz i)
  have inv i : M i * N i = 1 := (g i).1
  have b (c : ℝ) (h : q/2 < c) :
      ∀ᶠ i in F.b.U, ‖M i‖ ≤ Real.exp (c / F.W.t i) ∧ ‖N i‖ ≤ Real.exp (c / F.W.t i) := by
    filter_upwards [ha.eventually (ge_mem_nhds h)] with i hi
    have h' := Real.exp_le_exp.mpr
      ((le_div_iff₀' (F.b.t_pos i)).mpr (show F.b.t i * dark (w.m i) u ≤ c from hi))
    exact ⟨(g i).2.1.trans h', (g i).2.2.1.trans h'⟩
  let d : AdmissibleGate (w.Rack F) (w.Rack F) := AdmissibleGate.ofDoor
    ⟨M, N, MatrixIso.OK.of_operator_bounds (w.Rack F).post M N inv ⟨_, b _ (lt_add_one _)⟩
      (by
        refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
        change 0 = _ * Real.log ‖(M i).det‖ / _
        rw [show ‖(M i).det‖ = 1 from (g i).2.2.2, Real.log_one, mul_zero, zero_div])⟩
  refine lit (e := fun i => a i) d ⟨.refl _, fun c h => (b c h).mono fun _ => And.left,
    N, inv, fun c h => (b c h).mono fun _ => And.right⟩ hq ha z fun i => ?_
  have ht : (F.W.t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (F.b.t_pos i).ne'
  change _ • diagonal (r i) = _
  rw [← diagonal_smul, localDiag]
  congr 1
  ext1 j
  dsimp only [Pi.smul_apply,a,r,rot,smul_eq_mul]
  rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ ht, Complex.ofReal_exp, ← mul_assoc,
    ← Complex.exp_add, Complex.ofReal_neg, add_neg_cancel, Complex.exp_zero, one_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.CircleBounds
