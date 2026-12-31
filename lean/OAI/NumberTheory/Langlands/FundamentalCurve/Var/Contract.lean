module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Pace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Recover

/-!
# Probing a Leap by mixed columns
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
variable {C : Type}
variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]

namespace Arc

lemma Spring.contract (v : V.Resident)
    {p k} (s : D.Stack m p k) (hx : D.Legal m X) (ht : D.Formula T)
    (S : D.Spring X F T l u w)
    {F' : M.Rect m.A.pos ι} (h : M.PSD (F*Fᴴ - F'*F'ᴴ))
    (cap : D.mass T X ≤ u) (hr : 0 ≤ r) :
    V.taxes X F' r r T ≤ w + Fintype.card ι * (r*(u-l) + r*(u-l)) := by
  have e := (S.pace.mono hx S.good (M.psd_gram _) h).taxes s v hx S.good hr
  apply (mul_le_mul_iff_left₀ S.pos).mp
  rw [add_mul,mul_assoc]
  refine le_trans ?_ (add_le_add e le_rfl)
  unfold taxes
  rw [Finset.sum_mul,← Finset.card_univ]
  simp only [← nsmul_eq_mul, ← Finset.sum_const]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← v.toRegulated.tax_amp hx ht, add_mul,mul_assoc]
  refine (v.toRegulated.tax_lip hx _ (ht.amplify _) S.good hr hr).trans ?_
  apply add_le_add le_rfl
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hr
    rw [short,hx.mass_amplify ht,Sb.rk_top,sub_mul,inf_comm]
    exact sub_le_sub (mul_le_mul_of_nonneg_right cap S.pos.le) S.overlap
  · apply mul_le_mul_of_nonneg_left _ hr
    rw [short, sub_mul]
    exact sub_le_sub S.upper S.overlap

end Arc

namespace Parlor

lemma leap_contract (v : V.Resident) {x : M.Rect ι J.pos}
    (B : Book g ι m) (ht : D.Formula T)
    {a : m.A.pos → C} {j} (S : D.Leap B.p B.c a j B.X (B.aim*x) T l u w)
    (cap : rk (P.view B T) ≤ u)
    {W : M.Rect J.pos κ} (h : M.PSD (M.eye _ - W*Wᴴ)) (hr : 0 ≤ r) :
    P.charge (x*W) r r (P.view B T) ≤ w + Fintype.card κ * (r*(u-l) + r*(u-l)) := by
  rw [← charge_eq B ht,← Matrix.mul_assoc]
  refine le_trans (le_of_eq ?_) (S.spring.contract v S.s' S.legal (ht.extend S.e)
    (F' := S.rows*W) ?_ ?_ hr)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [v.toRegulated.tax_extend (S.free B.stack) S.legal ht, S.Y_base]
    rw [show (M.point (S.rows * W) j).submatrix S.e.a id =
      M.point (S.rows.submatrix S.e.a id * W) j by rfl, S.rows_base]
  · simpa only [ModeAlg.sandwich_apply,Matrix.mul_sub,M.mul_eye,Matrix.sub_mul,
      conjTranspose_mul,Matrix.mul_assoc] using h.sandwich S.rows
  · rw [S.legal.mass_extend (S.free B.stack) ht,S.Y_base,← P.rk_view B ht]
    exact cap

variable [MetricSpace L] [RankMetric L]
lemma contract_shape (v : V.Resident) (seen : P.Seen α)
    {x : M.Rect ι J.pos} (q : P.Quoted x α K)
    {W : M.Rect J.pos κ} (h : M.PSD (M.eye _ - W*Wᴴ)) (hr : 0 ≤ r) :
    P.charge (x*W) r r α ≤ K := by
  let f (e : ℝ) := K+e + Fintype.card κ *
    (r*((rk α+e)-(rk α-e)) + r*((rk α+e)-(rk α-e)))
  have c : ContinuousAt f 0 := by unfold f; fun_prop
  rw [show K = f 0 by simp [f]]
  refine ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall ?_)
  intro e he
  by_contra! low
  obtain ⟨m,B,U,hu,⟨cap,t⟩,⟨S⟩⟩ := recover v seen q
    (fun _ => ()) (fun _ => ()) (fun _ _ ne => (ne rfl).elim)
    ((continuous_rk.continuousAt.eventually
      (eventually_lt_nhds (lt_add_of_pos_right _ he))).and
     ((cont_charge (x*W) hr hr).continuousAt.eventually (eventually_gt_nhds low)))
    (sub_lt_self _ he) (lt_add_of_pos_right _ he) (lt_add_of_pos_right _ he)
  exact t.not_ge (leap_contract v B hu S cap.le h hr)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
