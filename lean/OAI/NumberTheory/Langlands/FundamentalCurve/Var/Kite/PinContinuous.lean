module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Pin
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Schur
import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Continuous

/-!
# Continuity of pin by splitting a cell
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]

namespace PinContinuous

variable {a b : L} (h : a ≤ b)

def three (h : a ≤ b) : FlagChain L 3 where
  cut := ![⊥, a, b, ⊤]
  cut_zero := rfl
  cut_last := rfl
  mono := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i; fin_cases i
    · exact bot_le
    · exact h
    · exact le_top

def four (c : RankIcc h) : FlagChain L 4 where
  cut := ![⊥, a, c.val, b, ⊤]
  cut_zero := rfl
  cut_last := rfl
  mono := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i; fin_cases i
    · exact bot_le
    · exact c.lower
    · exact c.upper
    · exact le_top

def jump (p : Price 3) (ℓ : ℝ) : Price 4 := ![p 0 - ℓ, p 1 - ℓ, p 1, p 2]

lemma jump_mono {p} (hp : Monotone p) {ℓ} (hℓ : 0 ≤ ℓ) : Monotone (jump p ℓ) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i; fin_cases i
  · exact sub_le_sub_right (hp (by decide : (0:Fin 3) ≤ 1)) _
  · exact sub_le_self _ hℓ
  · exact hp (by decide : (1:Fin 3) ≤ 2)

lemma charge (c : RankIcc h) (p ℓ x) :
    (four h c).charge (jump p ℓ) x =
      (three h).charge p x - ℓ * rk (x ⊓ c.val) := by
  rw [FlagChain.charge_steps, FlagChain.charge_steps]
  simp [jump, three, four, FlagChain.hi, Fin.sum_univ_succ, Fin.last]
  ring

lemma pressure (D : Degree L) {ℓ} (hℓ : 0 ≤ ℓ) (c : RankIcc h) (p) :
    (three h).pressure (tilt D ℓ c.val) p =
      (four h c).pressure D (jump p ℓ) := by
  unfold FlagChain.pressure
  congr 1
  apply iSup_congr
  intro x
  rw [tilt_apply hℓ, charge]
  by_cases hx : D x = ⊥
  · simp [hx]
  rw [← D.coe_rawD hx, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1; ring

end PinContinuous

namespace Flying

open PinContinuous
open scoped ModeAlg.BlockNorm

variable {K : Kite M ι L} {n : ℕ} {A : ℝ}

omit [CutOK L] in
lemma continuous_price (hf : K.Flying A)
    {G : FlagChain L n} (hg : K.regular G) {p} (hp : Monotone p) :
    Continuous (fun x => K.W G x p) := by
  classical
  have h := (hf G hg 1 M.pd_one 0 le_rfl (fun _ => ⊥) (fun _ => hg _)).continuous_mono
  exact h.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hp)

set_option backward.isDefEq.respectTransparency.types false in
lemma continuous_pin (hf : K.Flying A) (l : K.Laws)
    {G : FlagChain L n} (hg : K.regular G)
    (C : ∀ i, G.Cell i) (i) (hc : K.reg (C i).val)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    Continuous (fun z : M.Probe ι × ℝ => K.pin G C i z.1 z.2 ℓ) := by
  let c := C i
  let F := three (G.le i)
  have hr : K.regular F := by
    intro j; fin_cases j
    · exact l.bot
    · exact hg _
    · exact hg _
    · exact l.top
  have hr' : K.regular (four (G.le i) c) := by
    intro j; fin_cases j
    · exact l.bot
    · exact hg _
    · exact hc
    · exact hg _
    · exact l.top
  let D x := tilt (K.h x) ℓ c.val
  have hD : ∀ x j, D x (F.cut j) ≠ ⊥ := fun x j =>
    tilted_finite _ hℓ (l.hends hr x j) _
  have tot j : Continuous (fun x => (piece F (D x) (hD x) j).total) := by
    have aux U (hu : K.reg U) : Continuous (fun x => (D x U).toReal) := by
      have e x : (D x U).toReal = K.d (M.square x) U + ℓ * rk (U ⊓ c.val) := by
        unfold D
        rw [tilt_apply hℓ, l.agree x hu, ← EReal.coe_add, EReal.toReal_coe]
      simp_rw [e]
      exact ((M.eval (K.g U)).continuous_of_finiteDimensional.comp
        M.continuous_square).add continuous_const
    unfold piece
    simp_rw [Degree.total_slice]
    exact (aux _ (hr _)).sub (aux _ (hr _))
  have press p (hp : Monotone p) : Continuous (fun x => F.pressure (D x) p) := by
    unfold F D
    simp_rw [pressure _ _ hℓ c]
    exact hf.continuous_price hr' (jump_mono hp hℓ)
  have key := (continuous_piece F D hD tot press 1).comp
    (continuous_fst.prodMk (continuous_snd.add (continuous_const (y := ℓ/2))))
  refine (key.sub (continuous_const (y := ℓ/2 * rk c))).congr (fun z => ?_)
  rw [l.pin_profit hg hℓ, ← slice_tilt (G.le i) _ hℓ (l.hends hg z.1 _) (l.hends hg z.1 _) c]
  rfl

end Flying
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
