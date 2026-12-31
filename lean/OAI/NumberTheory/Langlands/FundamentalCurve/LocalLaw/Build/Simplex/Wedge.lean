module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Simplex.Slit
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Flag.FlagRay
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Legal
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Extending past the tie on a simplex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

namespace Simplex
variable {F : Family D} (S : Simplex F I) (t : Tie F S.z)

def W (r : ℝ) := (S.Y t.x).ray (S.B t) r

theorem X_one : (S.Y t.x).ray (S.X t.x) 1 = S.U := by
  apply Flag.ext
  apply (Flag.ray_on (S.Y_on t.x) (S.X_on t.x) zero_le_one).eq_of (S.realizes S.z)
  intro x
  rw [Vec.plus_other _ t.x,t.xi,add_comm]

theorem B_rank : rk (S.B t) = rk (S.X t.x) := by
  rw [Flag.rank,Flag.rank,Flag.layer_mean,Flag.layer_mean]
  congr 1
  exact integral_congr_ae (.of_forall fun _ => by rw [Flag.layer,Flag.layer,B_cut,S.slit_rank])

theorem W_one : S.W t 1 = S.U := by
  apply eq_of_le_of_rk_ge
  · apply Flag.ray_le
    intro a c
    rw [B_cut,inf_comm]
    rcases le_total 0 c with h | h
    · exact S.slit_Y t h a
    rw [S.slit_bot t h,bot_inf_eq]
    exact bot_le
  · rw [← S.X_one t,W, Flag.rank_ray _ _ zero_le_one, Flag.rank_ray _ _ zero_le_one,S.B_rank]

theorem W_price (r : Vec I) (e : Agree r S.z t.x) (h : r t.x ≤ 1) :
    S.W t (r t.x) = S.cost r := by
  have k : S.W t (r t.x) = (S.Y t.x).ray (S.X t.x) (r t.x) := by
    rcases h.eq_or_lt with b|b
    · rw [b,S.W_one,S.X_one]
    let p : Fraction := ⟨_, r.pos _, b⟩
    change (S.Y t.x).ray _ p.val = (S.Y t.x).ray _ p.val
    rw [Flag.ray_short,Flag.ray_short _ _ p,← W,S.W_one,S.X_one]
  rw [k]
  apply Flag.ext
  apply (Flag.ray_on (S.Y_on t.x) (S.X_on t.x) (r.pos _).le).eq_of (S.realizes r)
  intro x
  rw [Vec.plus_other _ t.x,add_comm]
  congr 1
  classical
  exact Finset.sum_congr rfl fun j hj => by rw [e j (Finset.mem_erase.mp hj).1]

theorem W_blend (p : Fraction) {a b c} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : c = (1-p.val)*a + p.val*b) :
    blend p (S.W t a) (S.W t b) = S.W t c :=
  Flag.ray_blend _ _ _ ha hb hc e

variable {r : ℝ}

theorem W_high (h : 1 ≤ r) : S.W t r = S.U.ray (S.B t) (r-1) := by
  rw [← S.W_one t,W,W, ← Flag.ray_add _ _ zero_le_one (sub_nonneg.mpr h)]
  ring_nf

theorem W_swap (h : 1 ≤ r) : S.W t.swap r = S.W t r := by
  rw [S.W_high _ h,S.W_high _ h,S.B_swap]

/-- Legendre formula on the slit branch. -/
theorem W_cut (h : 1 ≤ r) (s) :
    (S.W t r).cut s =
      ⨅ c : Ici (0:ℝ), (S.move t c.val).pre (S.U.cut (s-r*c.val)) := by
  rw [S.W_high _ h,Flag.ray_cut_nonneg _ _ (sub_nonneg.mpr h)
    (by rw [B_cut,S.slit_bot _ le_rfl])]
  exact iInf_congr fun c => by
    rw [S.move_pre _ c.property,B_cut]
    ring_nf

theorem W_legal (h : 0 < r) (s) : Legal ((S.W t r).cut s) S.test := by
  rcases le_total r 1 with k | k
  · have a := S.W_price t _ (S.z.agree t.x r h) (by simpa)
    rw [Vec.set_eq] at a
    rw [a]
    exact S.legal _ _
  rw [S.W_cut _ k]
  exact Legal.meet fun _ => (S.legal _ _).pre _ (S.commute _)

theorem W_shift (h : 1 ≤ r) {c} (hc : 0 ≤ c) (s) :
    (S.move t c).img ((S.W t r).cut (s+r*c)) ≤ (S.W t r).cut s := by
  rw [S.W_cut _ h,S.W_cut _ h]
  refine le_iInf fun a => ((S.move t c).gc ..).mpr ?_
  have k : 0 ≤ a.val := a.property
  unfold move
  rw [← t.pre k hc (S.legal S.z _)]
  refine iInf_le_of_le (⟨a.val+c,add_nonneg k hc⟩ : Ici (0:ℝ)) ?_
  dsimp only
  exact le_of_eq (by ring_nf)

end Simplex
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
