module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Payload
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
public import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeBounds
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Matrix series in the jet theory

Taylor expansion API, norm estimates in the sup operator norm, inverse
coordinate change formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl

theorem matSeries_congr (h : f =ᶠ[𝓝 x] f') :
    matSeries x f = matSeries x f' := by
  refine Matrix.ext fun i j => taylorSeries_congr ?_
  filter_upwards [h] with z hz using congrArg (· i j) hz

theorem matSeries_const (x : ℂ) (C : Matrix I J ℂ) :
    matSeries x (fun _ => C) = C.map PowerSeries.C :=
  Matrix.ext fun _ _ => taylorSeries_const ..

@[simp] theorem matSeries_zero (x : ℂ) : matSeries x (fun _ => (0 : Matrix I J ℂ)) = 0 := by
  rw [matSeries_const]; simp

@[simp] theorem matSeries_one [DecidableEq I] (x : ℂ) :
    matSeries x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [matSeries_const]; simp


theorem matSeries_kronecker_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    matSeries x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ)) = matSeries x f ⊗ₖ 1 := by
  refine Matrix.ext fun i j => ?_
  by_cases h : i.2 = j.2 <;>
    simp [matSeries_apply, Matrix.one_apply, h]

@[simp] theorem matSeries_constantCoeff (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    (matSeries x f).map PowerSeries.constantCoeff = f x :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

theorem matSeries_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    matSeries x (fun z => A.map (Polynomial.eval z)) = asSeries (move x A) :=
  Matrix.ext fun _ _ => taylorSeries_polynomial ..

theorem matSeries_poly_zero (A : Matrix I J ℂ[X]) :
    matSeries 0 (fun z => A.map (Polynomial.eval z)) = asSeries A := by
  rw [matSeries_poly, move_zero]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]

theorem analyticAt_op_poly (x : ℂ) (A : Matrix I J ℂ[X]) :
    AnalyticAt ℂ (fun z => A.map (Polynomial.eval z)) x :=
  analyticAt_op_iff.mpr fun i j => AnalyticOnNhd.eval_polynomial (A i j) _ trivial

theorem matSeries_add (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z + f' z) = matSeries x f + matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_add (h.op_apply i j) (h'.op_apply i j)

theorem matSeries_sub (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ f' x) :
    matSeries x (fun z => f z - f' z) = matSeries x f - matSeries x f' :=
  Matrix.ext fun i j => taylorSeries_sub (h.op_apply i j) (h'.op_apply i j)

theorem matSeries_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    matSeries x (fun z => f z * g z) = matSeries x f * matSeries x g := by
  refine Matrix.ext fun i j => ?_
  simp only [matSeries_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (f := fun a z => f z i a * g z a j)
    (fun a _ => (h.op_apply i a).mul (k.op_apply a j))]
  exact Finset.sum_congr rfl fun a _ => taylorSeries_mul (h.op_apply i a) (k.op_apply a j)

theorem _root_.AnalyticAt.op_kron {k : ℂ → Matrix S T ℂ}
    (h : AnalyticAt ℂ f x) (h' : AnalyticAt ℂ k x) :
    AnalyticAt ℂ (fun z => f z ⊗ₖ k z) x :=
  analyticAt_op_iff.mpr fun i j => (h.op_apply i.1 j.1).mul (h'.op_apply i.2 j.2)


theorem _root_.Matrix.hasSum_iff_entry {I J R α : Type*} [AddCommMonoid R]
    [TopologicalSpace R] {f : α → Matrix I J R} {A : Matrix I J R} {L : SummationFilter α} :
    HasSum f A L ↔ ∀ i j, HasSum (fun n => f n i j) (A i j) L := by
  unfold HasSum
  change Tendsto (fun s i j => (∑ n ∈ s, f n) i j) _ (𝓝 (fun i j => A i j)) ↔ _
  simp only [Matrix.sum_apply]
  exact tendsto_pi_nhds.trans (forall_congr' fun _ => tendsto_pi_nhds)

theorem matSeries_coeff (h : AnalyticAt ℂ f x) (n : ℕ) :
    (matSeries x f).map (PowerSeries.coeff n) = tcoeff f x n := by
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp h.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (ball x r) := AnalyticOnNhd.differentiableOn hb
  refine Matrix.ext fun i j => coeff_taylorSeries_of_eventually_hasSum
    (a := fun n => tcoeff f x n i j) ?_ n
  filter_upwards [ball_mem_nhds x hr] with z hz
  refine (Matrix.hasSum_iff_entry.mp
    (Complex.hasSum_taylorSeries_on_ball hd hz) i j).congr_fun ?_
  intro k
  simp only [tcoeff, Matrix.smul_apply, smul_eq_mul]
  ring

theorem hasSum_matSeries (hf : DifferentiableOn ℂ f (ball x r)) {z} (hz : z ∈ ball x r) :
    HasSum (fun n => (z-x)^n • (matSeries x f).map (PowerSeries.coeff n)) (f z) := by
  have ha := hf.analyticAt (ball_mem_nhds x (pos_of_mem_ball hz))
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  rw [matSeries_coeff ha, tcoeff, smul_comm]

theorem norm_matSeries_coeff_le (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r)) {C : ℝ}
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ C) (n : ℕ) :
    ‖(matSeries x f).map (PowerSeries.coeff n)‖ ≤ C / r ^ n := by
  rw [matSeries_coeff (hf x (mem_closedBall_self hr.le))]
  exact norm_tcoeff_le hr (hf.differentiableOn.diffContOnCl_ball Set.Subset.rfl) hb n


open Real

theorem paid_matSeries_coeff {a b : ℝ} (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) (n : ℕ) :
    Paid (b + n * a) ((matSeries x f).map (PowerSeries.coeff n)) := by
  refine Paid.of_op ((norm_matSeries_coeff_le ((exp_pos _).trans_le hr) hf hb n).trans ?_)
  rw [exp_add, ← div_inv_eq_mul, ← exp_neg, ← mul_neg, exp_nat_mul]
  exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le hr n)

theorem paid_conv_matSeries (p q : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hr : exp (-a) ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall x r))
    (hb : ∀ z ∈ sphere x r, ‖f z‖ ≤ exp b) :
    Paid (b + p * a + q) (conv p q (matSeries x f)) := by
  refine (Paid.conv (a := b + p * a) p q (fun i hi => (paid_matSeries_coeff hr hf hb i).mono
      (by gcongr))).mono ?_
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) fee_le)


/-! ## Action on finite jets -/

/-- Action by multiplication on `m`-jets at `x`. -/
abbrev germJet (m : ℕ) (x : ℂ) (f : ℂ → Matrix I J ℂ) :=
  conv m m (matSeries x f)

variable (m : ℕ)

section
omit [Fintype I] [Fintype J]
theorem germJet_congr (h : f =ᶠ[𝓝 x] f') :
    germJet m x f = germJet m x f' := by rw [germJet, matSeries_congr h]

theorem germJet_const (x : ℂ) (A : Matrix I J ℂ) :
    germJet m x (fun _ => A) = 1 ⊗ₖ A := by rw [germJet, matSeries_const, conv_map_C]

@[simp] theorem germJet_one [DecidableEq I] (x : ℂ) :
    germJet m x (fun _ => (1 : Matrix I I ℂ)) = 1 := by
  rw [germJet_const, one_kronecker_one]

omit [Fintype S] in
theorem layout_germJet_kron_one [DecidableEq S] (x : ℂ) (f : ℂ → Matrix I J ℂ) :
    layout (germJet m x (fun z => f z ⊗ₖ (1 : Matrix S S ℂ))) =
      germJet m x f ⊗ₖ 1 := by rw [germJet, matSeries_kronecker_one, layout_conv_tensor_one]
end

theorem germJet_mul (h : AnalyticAt ℂ f x) (k : AnalyticAt ℂ g x) :
    germJet m x (fun z => f z * g z) = germJet m x f * germJet m x g := by
  unfold germJet
  rw [matSeries_mul h k, conv_mul_conv le_rfl]


variable [DecidableEq I]

theorem _root_.AnalyticAt.op_unit_inv {u : ℂ → GL I ℂ}
    (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    AnalyticAt ℂ (fun z => (u z)⁻¹.val) x := by
  simp only [GeneralLinearGroup.coe_inv]
  exact h.op_inv (u x).isUnit

theorem germJet_mul_inv {u : ℂ → GL I ℂ} (h : AnalyticAt ℂ (fun z => (u z).val) x) :
    germJet m x (fun z => (u z).val) * germJet m x (fun z => (u z)⁻¹.val) = 1 := by
  rw [← germJet_mul m h h.op_unit_inv]
  simp only [Units.mul_inv, germJet_one]

variable {B : Base} {u v : B.plane → GL I ℂ}

/-- Approach a gauge in local coordinate. -/
abbrev localMat (u : B.plane → GL I ℂ) (z : ℂ) :=
  (u (toU B.poles z)).val

theorem intoJet_mul_fromJet_aux (u v : B.plane → GL I ℂ) :
    intoJet m u * fromJet m v =
      germJet m B.a (localMat u) * germJet m B.a (localMat v⁻¹) := by
  rw [intoJet, fromJet, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ _),
    ← mul_kronecker_mul, shiftMatrix_mul_neg, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  rfl

theorem intoJet_mul_fromJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    intoJet m u * fromJet m u = 1 :=
  (intoJet_mul_fromJet_aux m u u).trans (germJet_mul_inv m
    (u := fun z => u (toU _ z)) h)


theorem fromJet_mul_intoJet_self (h : AnalyticAt ℂ (localMat u) B.a) :
    fromJet m u * intoJet m u = 1 :=
  _root_.mul_eq_one_comm.mp (intoJet_mul_fromJet_self m h)

theorem _root_.AnalyticAt.localMat_inv (h : AnalyticAt ℂ (localMat u) x) :
    AnalyticAt ℂ (localMat u⁻¹) x :=
  AnalyticAt.op_unit_inv (u := fun z => u (toU _ z)) h

theorem intoJet_mul_fromJet (h : AnalyticAt ℂ (localMat u) B.a)
    (k : AnalyticAt ℂ (localMat v) B.a) :
    intoJet m u * fromJet m v = germJet m B.a (localMat (u * v⁻¹)) :=
  (intoJet_mul_fromJet_aux m u v).trans (germJet_mul m h k.localMat_inv).symm

theorem intoJet_one :
    intoJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (B.a:ℂ) ⊗ₖ 1 := by
  unfold intoJet
  change germJet m B.a (fun _ => 1) * _ = _
  rw [germJet_one, Matrix.one_mul]

theorem fromJet_one :
    fromJet m (1 : B.plane → GL I ℂ) = shiftMatrix m m (-(B.a:ℂ)) ⊗ₖ 1 := by
  unfold fromJet
  change _ * germJet m B.a (fun _ => 1) = _
  rw [germJet_one, Matrix.mul_one]


end
/-! ## Memory and warping -/

variable {K X X' X'' Y Y' Y'' U V : Type}
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V]

theorem warped_id [Semiring K] [DecidableEq X] [DecidableEq Y]
    (A : Matrix (Y × V) (X × U) K) :
    warped 1 A 1 = A := by
  rw [warped, one_kronecker_one, one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

theorem warped_warped [CommSemiring K] (D : Matrix Y'' Y' K) (C : Matrix Y' Y K)
    (A : Matrix (Y × V) (X × U) K) (E : Matrix X X' K) (F : Matrix X' X'' K) :
    warped D (warped C A E) F = warped (D * C) A (E * F) := by
  unfold warped
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

theorem Paid.warped [NormedField K] {a b c : ℝ} {C : Matrix Y' Y K}
    {A : Matrix (Y × V) (X × U) K} {E : Matrix X X' K}
    (ha : Paid a C) (hb : Paid b A) (hc : Paid c E) :
    Paid (a + b + c) (warped C A E) :=
  ((ha.kron_one V).mul hb).mul (hc.kron_one U)


theorem warped_mul [CommSemiring K] {Z W : Type} [Fintype Z] [Fintype W]
    [DecidableEq X] [DecidableEq W]
    (C : Matrix Y'' Y K) (A : Matrix (Y × V) (X × U) K)
    {E : Matrix X X' K} {F : Matrix X' X K} (h : E * F = 1)
    (B : Matrix (X × U) (Z × W) K) (G : Matrix Z X'' K) :
    warped C A E * warped F B G = warped C (A * B) G := by
  unfold warped
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (E ⊗ₖ _), ← Matrix.mul_assoc (E ⊗ₖ _),
    ← mul_kronecker_mul, h, Matrix.one_mul, one_kronecker_one, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

variable {B : Base} {S M : ℕ → Type}
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

namespace Tape

variable (t : Tape ℂ) (m q : ℕ) (H : Meters B S) (F : Steps S M (PowerSeries ℂ))

theorem gate_eq_warped_view
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.gate m q F =
      warped (fromJet m (H q)) (t.view m q H F) (intoJet m (H 0)) := by
  rw [view, warped_warped, fromJet_mul_intoJet_self m h, fromJet_mul_intoJet_self m k,
    warped_id]


theorem view_eq_warped (H' : Meters B S)
    (h : AnalyticAt ℂ (localMat (H 0)) B.a)
    (k : AnalyticAt ℂ (localMat (H q)) B.a)
    (h' : AnalyticAt ℂ (localMat (H' 0)) B.a)
    (k' : AnalyticAt ℂ (localMat (H' q)) B.a) :
    t.view m q H F =
      warped (germJet m B.a (localMat (H q * (H' q)⁻¹))) (t.view m q H' F)
        (germJet m B.a (localMat (H' 0 * (H 0)⁻¹))) := by
  rw [view, gate_eq_warped_view t m q H' F h' k', warped_warped,
    intoJet_mul_fromJet m k k', intoJet_mul_fromJet m h' h]

theorem view_zero (h : AnalyticAt ℂ (localMat (H 0)) B.a) : t.view m 0 H F = 1 := by
  rw [view, warped, gate_zero, Matrix.mul_one, ← mul_kronecker_mul,
    intoJet_mul_fromJet_self m h, Matrix.one_mul, one_kronecker_one]

theorem view_succ (h : AnalyticAt ℂ (localMat (H q)) B.a) :
    t.view m (q+1) H F =
      warped (intoJet m (H (q+1))) (layout (t.sandwich m q (F q))) (fromJet m (H q))
        * t.view m q H F := by
  rw [view, gate_succ, view, warped_mul _ _ (fromJet_mul_intoJet_self m h)]

end Tape
end OAI.NumberTheory.Transcendence.MumfordTate.L
