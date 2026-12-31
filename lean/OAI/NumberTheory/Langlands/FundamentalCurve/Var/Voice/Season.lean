module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Harvest
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# At two pivotal rates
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
namespace Voice
open Arc Filter Topology
variable {R ε μ : ℝ}

/-- Conditions set before the slow-rate limit. Left endpoint R (larger rate),
right endpoint 1−ε. -/
structure Year (M : ModeAlg) (J : Shape) (R ε μ H : ℝ) : Prop where
  ep : 0 < ε
  ep' : 0 < 1 - ε
  left : 1 - ε ≤ R
  fine : 0 < μ
  high : 2*M.a*(R+ε) ≤ H
  tight : 1 ≤ (1 + μ) * M.crop J.pos (1 - ε)

structure Season {V : Voice D} {J : Shape} {δ : ℝ} {n : ℕ} (c : V.Coil J δ n)
    (m : Machine D.P) (X : M.Sq m.A.pos) (F : M.Rect m.A.pos J.pos)
    (R ε μ H q : ℝ)
    extends Year M J R ε μ H where
  t : ℝ
  speed : 0 < t
  tip : Arc.tip R ε t ≤ 1
  harvestL : D.Harvest J H (R+ε) μ n
  harvestR : D.Harvest J H ε μ n
  thresh : D.Thresh J R ε t μ n
  legalL : D.Legal ((m.plus c.B).plus J)
    (M.pre ε t q X F (Real.sqrt δ) c.P c.R R)
  legalR : D.Legal ((m.plus c.B).plus J)
    (M.pre ε t q X F (Real.sqrt δ) c.P c.R (1-ε))
  free : D.Free (D.climb (m.plus c.B) J)

namespace Year
variable (y : Year M J R ε μ H)
include y

lemma Rp : 0 < R := y.ep'.trans_le y.left

lemma Hp : 0 < H := (mul_pos (by have := M.a_pos; positivity) (add_pos y.Rp y.ep)).trans_le y.high

lemma seasons [GrowthTheorem] [SurfaceTheorem] {p k} (s : D.Stack m p k)
    (hx : D.Legal m X) (F : M.Rect m.A.pos J.pos) (V : Voice D) (δ : ℝ) :
    ∀ᶠ n in atTop, ∀ (c : V.Coil J δ n), ∀ᶠ q in atTop,
      Nonempty (Season c m X F R ε μ H q) := by
  have h := (s.legal_iff _).mp hx
  let a := Real.sqrt δ
  obtain ⟨q₀,l,r⟩ := ((h.eventually_pre F ε a R).and
    (h.eventually_pre F ε a (1-ε))).exists
  have small : ∀ᶠ t in 𝓝 0, tip R ε t ≤ 1 :=
    (show Continuous (tip R ε) from
      (((continuous_id.pow 2).mul continuous_const).mul continuous_const).div_const _
      ).continuousAt.eventually (ge_mem_nhds (by simp [tip]))
  have speed : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,ht,L,U⟩ := (speed.and
    ((small.and (l.and r)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have hi := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left y.Rp.le)
    (mul_nonneg (by norm_num) M.a_pos.le)).trans y.high
  filter_upwards [D.harvest J (add_pos y.Rp y.ep) y.fine y.high, D.harvest J y.ep y.fine hi,
    D.thresh J y.Rp y.ep (show 0 < t from pt) y.fine ht] with n hl hr hs
  intro c
  filter_upwards [eventually_ge_atTop q₀] with q hq
  let S := s.plus (A := c.B) (fun _ => token)
  refine ⟨⟨y,t,pt,ht,hl,hr,hs,?_,?_,S.free (S.turret J) _ (fun _ => rfl)⟩⟩
  · exact ((S.plus (fun _ => token)).legal_iff _).mpr ((L _ _ _ c.phase' c.fan).pre_mono hq)
  · exact ((S.plus (fun _ => token)).legal_iff _).mpr ((U _ _ _ c.phase' c.fan).pre_mono hq)

end Year

lemma eventually_tight (M : ModeAlg) (J : Shape) (hμ : 0 < μ) :
    ∀ᶠ ε in 𝓝 0, 1 ≤ (1+μ) * M.crop J.pos (1-ε) := by
  have h : ContinuousAt (fun ε => (1+μ) * M.crop J.pos (1-ε)) 0 :=
    by
      unfold ModeAlg.crop
      exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simp)))
  exact h.eventually (le_mem_nhds (by simpa [ModeAlg.crop]))

end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
