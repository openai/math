module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Spring
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice.Secant

/-!
# One-sided loss rates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var


open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}

variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]


namespace Arc

variable (D) in
/-- Eventual upper bound on loss rate. -/
def Pace (X : M.Sq m.A.pos) (T : Rule m E) (Y : M.Sq m.A.pos) (w : ℝ) :=
  ∀ᶠ z in 𝓝[>] (0:ℝ), D.mass T X - D.mass T (X + z • Y) ≤ z*w

theorem Spring.pace (s : D.Spring X F T l u w) :
    D.Pace X s.Z (F*Fᴴ) (w * len N s.G) :=
  s.ray.mono fun _ h => h.trans_eq (mul_assoc ..)

lemma Legal.move (hx : D.Legal m X) {Y} (hy : M.PSD Y) {z : ℝ} (hz : 0 ≤ z) :
    D.Legal m (X + z • Y) :=
  hx.mono (by rw [add_sub_cancel_left]; exact hy.smul hz)

variable {Y Y' : M.Sq m.A.pos}

namespace Pace

lemma mono [SurfaceTheorem] (h : D.Pace X T Y w)
    (hx : D.Legal m X) (ht : D.Formula T) (hy' : M.PSD Y') (hy : M.PSD (Y-Y')) :
    D.Pace X T Y' w := by
  unfold Pace at *
  filter_upwards [h,self_mem_nhdsWithin] with z h (hz : 0 < z)
  refine (sub_le_sub le_rfl (D.surface.anti ht (hx.move hy' hz.le)
    (hx.move (hy'.of_sub hy) hz.le) ?_)).trans h
  rw [add_sub_add_left_eq_sub, ← smul_sub]
  exact hy.smul hz.le

lemma widen (h : D.Pace X T Y w) (hle : w ≤ u) : D.Pace X T Y u := by
  unfold Pace at *
  filter_upwards [h,self_mem_nhdsWithin] with z h (hz : 0 < z)
  exact h.trans (mul_le_mul_of_nonneg_left hle hz.le)

lemma smul (h : D.Pace X T Y w) {c : ℝ} (hc : 0 < c) :
    D.Pace X T (c • Y) (c*w) := by
  have td : Tendsto (fun z => z*c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hz => mul_pos hz hc)
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (continuousAt_id (x := 0))).mul_const c
  unfold Pace at *
  simpa only [smul_smul, ← mul_assoc] using td.eventually h

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
lemma taxes {F : M.Rect m.A.pos ι} (h : D.Pace X T (F*Fᴴ) w)
    {p k} (s : D.Stack m p k) (v : V.Resident)
    (hx : D.Legal m X) (ht : D.Formula T) (hr : 0 ≤ r) :
    V.taxes X F r r T ≤ w := by
  let f (z : ℝ) := V.taxes X F r r T / (1+(Fintype.card ι)*(z*r))
  have td : ContinuousAt f 0 := by unfold f; fun_prop (disch := simp)
  rw [show V.taxes X F r r T = f 0 by simp [f]]
  apply le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) td.tendsto)
  unfold Pace at *
  filter_upwards [h,self_mem_nhdsWithin] with z h (hz : 0 < z)
  apply (mul_le_mul_iff_right₀ hz).mp
  refine le_trans ?_ h
  unfold f
  rw [← mul_div_assoc]
  exact le_sub_comm.mp (v.secant s hx ht F hz hr)

end Pace
end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
