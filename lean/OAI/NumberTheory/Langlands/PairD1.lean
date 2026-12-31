module

public import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.RectLayer

/-! # Pairing with bounded scores is d1-Lipschitz -/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory.Langlands

open _root_.MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {F G H : Score L} {M : ℝ}

lemma Score.abs_pair_ind_sub_le_range (hm : 0 ≤ M) (h : H.InRange (-M) M) (x y : L) :
    |H.pair (.ind x) - H.pair (.ind y)| ≤ M * rdist x y := by
  refine ((addsTo_pair_ind hm h x).sub (addsTo_pair_ind hm h y)).abs_le
    (AddsTo.const _ (rdist x y/2)) ?_ |>.trans ?_
  · intro t
    have e (z x : L) : rk (z ⊓ x) - rk x / 2 = (rk z - rdist z x)/2 := by
      unfold rdist gap
      rw [inf_comm x z]
      ring
    rw [e, e]
    have h₁ := rdist_triangle (H.ge t) x y
    have h₂ := rdist_triangle (H.ge t) y x
    rw [rdist_comm y x] at h₂
    rw [abs_le]
    constructor <;> linarith
  · rw [bandVol_mass hm]
    exact le_of_eq (by ring)

lemma Score.abs_pair_sub_le_d1 (hf : F.L1) (hg : G.L1) (hm : 0 ≤ M)
    (h : H.InRange (-M) M) :
    |F.pair H - G.pair H| ≤ M * F.d1 G := by
  have ha (X : Score L) (hx : X.L1) : AddsTo volume (H.pairLayer X) (X.pair H) := by
    rw [pair_comm]
    obtain ⟨a,b⟩ := Bounded.pair_by_layer (show H.Bounded from ⟨_,_,h⟩) hx
    exact ⟨a,b.symm⟩
  have hb : AddsTo volume (fun t => rdist (F.ge t) (G.ge t)) (F.d1 G) :=
    ⟨integrable_rdist_ge hf hg, (d1_eq_integral _ _).symm⟩
  refine ((ha F hf).sub (ha G hg)).abs_le (hb.const_mul M) ?_
  intro t
  rw [pairLayer, pairLayer, sub_sub_sub_cancel_right]
  exact abs_pair_ind_sub_le_range hm h _ _

lemma Score2.abs_pair_sub_le_d1 (F G : Score2 L) (hm : 0 ≤ M)
    (h : H.InRange (-M) M) :
    |F.pair H - G.pair H| ≤ M * F.d1 G :=
  Score.abs_pair_sub_le_d1 F.l2.l1 G.l2.l1 hm h

end OAI.NumberTheory.Langlands
