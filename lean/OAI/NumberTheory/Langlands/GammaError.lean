module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.PairCut
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.TripleLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.Degree.OptCharges
import OAI.NumberTheory.Langlands.Degree.CapacityPenalty

/-!
# One-sided error bound for sections at a varying cylinder

This is the penalty argument we need for peeling. A fixed cut `p`
is tensored with a possibly varying horizontal factor `n`. Section
gap to `n ⊗ p` is `o(rank n)` provided input lies in the cylinder on
`n` with gap `o(rank n)` modulo the cylinder on `p`.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac NNReal
open ArithmeticIntersections Arith

namespace Degree

variable {L M N : Type*} [CompleteLattice L] [Ranked L]
    [CompleteLattice M] [Ranked M] [CompleteLattice N] [Ranked N]
    [CutOK L] [CutOK M] [CutOK N]

/-- Variant of `capacity_le_of_penalty` with an upper bound constraint. -/
private theorem capacity_err (D : Degree N) (s : ℝ≥0) {z b : N} (hz : z ≤ b) (a : N) (w : ℝ) :
    D.capacity z w ≤ (D.penalize a s).capacity b w + s * gap z a := by
  refine D.capacity_le_of_reward fun x hx d hd => ?_
  rw [← sub_le_iff_le_add, ← EReal.coe_le_coe_iff]
  apply le_trans _ ((D.penalize a s).reward_le_capacity _ (hx.trans hz))
  rw [penalize_reward, sub_eq_add_neg, EReal.coe_add]
  exact add_le_add hd (EReal.coe_le_coe <| neg_le_neg <|
    mul_le_mul_of_nonneg_left (gap_mono_left hx a) s.2)

private theorem PairTensorLaw.cap_err {D : Degree L} {E : Degree M}
    {H : Degree N} {P : IndepPair L M N} (h : PairTensorLaw D E H P)
    {b : M} (hb : E.capacity b 0 = 0)
    (s : ℝ≥0) {z : N} (hz : z ≤ P.right b) (a : L) (w : ℝ) :
    H.capacity z w ≤
      (D.penalize a s).capacity ⊤ w * rk b + s * gap z (P.left a) := by
  refine (H.capacity_err s hz _ w).trans (add_le_add ?_ le_rfl)
  have hh := (h.penalty_left a s).capacity_right_le b w 0
  rwa [add_zero, hb, mul_zero, add_zero] at hh

end Degree

namespace WireSys

variable {C : Ac} [Tensor C] (S : WireSys C) [S.Independent]
    {X Y Z : C}

theorem rk_cyl13_inf (p : S.pred (X ⊗ₒ Z)) (q : S.pred Y) :
    rk (S.ten.lcyl X (S.ten.cyl Z q) ⊓ S.ten.cyl13 Y p) = rk p * rk q := by
  let b := (IsoA.refl X).tensor (tBraid Z Y)
  have hb : S.map b.hom (S.ten.lcyl X (S.ten.lcyl Z q)) =
      S.ten.lcyl X (S.ten.cyl Z q) := by
    rw [← S.ten.braid_lcyl, TensorPP.lcyl_map]
    rfl
  rw [inf_comm, ← hb]
  change rk (S.map b.hom _ ⊓ _) = _
  rw [← S.map_hom_inf, S.rk_map_hom, ← S.ten.assoc_lcyl]
  rw [TensorPP.cyl12, ← S.map_hom_inf, S.rk_map_hom]
  exact S.rk_rect p q

end WireSys

namespace FundamentalCurve.Tower

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {X Y : B.R.N} [GammaAPI] [B.Valid] [T.Valid]
    [SecondCountableTopology T.K] (A : T.Atlas) [A.Valid]
    (y : J) {w : ℝ} (hw : 0 ≤ w)

namespace Atlas

open Filter

theorem rk_Γ_rect_left (p : (T.prod J).pred Y) {n : (T.prod J).pred X}
    (hn : (T.const y).mem n) :
    rk (A.Γ y hw ((T.prod J).ten.rect n p)) = rk (A.Γ y hw p) * rk n := by
  rw [(A.gammaLaws y hw).rect_left hn]
  exact (T.prod J).rk_cyl13_inf ..

variable [ActiveAPI] [HaveTiltTrick] [ChargeTensorAPI]

private theorem rk_Γ_cyl_le (p : (T.prod J).pred Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {X} (n : (T.prod J).pred X) (u : (T.prod J).pred (X ⊗ₒ Y)),
      u ≤ (T.prod J).ten.cyl Y n →
      rk (A.Γ y hw u) ≤
        (rk (A.Γ y hw p) + ε) * rk n + c * gap u ((T.prod J).ten.lcyl X p) := by
  let e := T.active y
  let D := (e.F.bundle Y).degree
  let m := A.tape.mult
  have hm : 0 < m := A.tapeValid.mult_pos
  have hr : rk (A.Γ y hw p) = m * D.capacity (e.cut p) w :=
    (A.gammaLaws y hw).rank e p
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0,
      m * (D.penalize (e.cut p) s).capacity ⊤ w ≤ rk (A.Γ y hw p) + ε := by
    rw [hr]
    exact (((D.tendsto_capacity_penalize_top (e.cut p) w).const_mul m).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε))).exists
  refine ⟨m * s, mul_nonneg hm.le s.2, ?_⟩
  intro X n u hu
  have hn : (e.F.bundle X).degree.capacity (e.cut n) 0 = 0 := by
    apply le_antisymm _ (Degree.capacity_nonneg ..)
    apply le_trans ((e.F.bundle X).degree.capacity_mono le_top _)
    rw [Degree.capacity_top, neg_zero, (e.neutral_bundle X).profit_zero]
  have he := e.cut₂_le_cut₂.mpr hu
  rw [e.cut₂_cyl] at he
  have hc := ((e.F.bundle X).pairTensorLaw (e.F.bundle Y)).swap.cap_err hn s he (e.cut p) w
  change _ ≤ (D.penalize (e.cut p) s).capacity ⊤ w * rk (e.cut n) +
    s * gap (e.cut₂ u) ((tLeft (e.F.bundle X).gen).sub (e.cut p)) at hc
  rw [← e.cut₂_lcyl, e.gap_cut₂, e.rk_cut] at hc
  rw [(A.gammaLaws y hw).rank e u, ← e.capacity_cut₂]
  refine (mul_le_mul_of_nonneg_left hc hm.le).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hs (rk_nonneg _)) le_rfl

/-- Uniform absolute continuity at the clear-cylinder scale. -/
theorem Γ_error (p : (T.prod J).pred Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {X} {n : (T.prod J).pred X}, (T.const y).mem n →
      ∀ {u : (T.prod J).pred (X ⊗ₒ Y)}, u ≤ (T.prod J).ten.cyl Y n →
        gap (A.Γ y hw u) (A.Γ y hw ((T.prod J).ten.rect n p)) ≤
          ε * rk n + c * gap u ((T.prod J).ten.lcyl X p) := by
  obtain ⟨c, hc, h⟩ := A.rk_Γ_cyl_le y hw p ε hε
  refine ⟨c, hc, fun {X n} hn {u} hu => ?_⟩
  let v := (T.prod J).ten.rect n p
  have hv : v ≤ (T.prod J).ten.lcyl X p := inf_le_right
  have hg : gap (u ⊔ v) ((T.prod J).ten.lcyl X p) = gap u ((T.prod J).ten.lcyl X p) := by
    rw [gap_eq, sup_assoc, sup_eq_right.mpr hv, gap_eq]
  specialize h n (u ⊔ v) (sup_le hu inf_le_left)
  rw [hg] at h
  have hh : A.Γ y hw u ⊔ A.Γ y hw v ≤ A.Γ y hw (u ⊔ v) :=
    sup_le ((A.gammaLaws y hw).mono le_sup_left) ((A.gammaLaws y hw).mono le_sup_right)
  rw [gap_eq, A.rk_Γ_rect_left y hw p hn, sub_le_iff_le_add]
  exact ((rk_mono hh).trans h).trans_eq (by ring)

end Atlas
end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands
