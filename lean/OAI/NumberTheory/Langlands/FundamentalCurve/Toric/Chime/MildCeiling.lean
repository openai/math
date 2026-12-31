module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Mild
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Frontier
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Gap
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.Size.Slack
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSHeatTransfer
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallCompare

/-!
# Heat ceiling at the frontier
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}
variable {rep : ι → Fin N → Fin N}

namespace Chime

open Optimization.Langlands
open Link BS
variable (base x y : Chime R rel N)
variable [NeZero N]
open Real

def bill (F : BS (A ⊗ᵣ x.a)) :=
  (x.root.see F).heat (roof (fun j => (x.tip j).see F)) 1

def Ceiling (p : Bank R rel) (P : ℕ) (rep : ι → Fin N → Fin N) (v : ℝ) :=
  ∀ {z : Chime R rel N}, z.Good P rep → Word base z → z.time ≤ Thermal.horizon P →
    ∀ {E : Reg R} {F : BS (E ⊗ᵣ z.a)}, z.Mild P rep F →
      Support p z.cell F (z.time*v) →
      z.bill F ≤ exp (z.time/2 + P)

private lemma bill_pad (F : BS (A ⊗ᵣ x.a)) (B : Reg R) :
    x.bill (F.pad B) = x.bill F := by
  unfold bill
  simp_rw [BS.pad, Shot.mv_see, Shot.widen_see]
  rw [← mv_roof, heat_mv]
  unfold BS.widen
  rw [← mv_roof, heat_mv, ← tensor_roof, heat_tensor, zero_heat, one_mul]

variable {x} {F : BS (A ⊗ᵣ x.a)}

private lemma Mild.sector (s : Size P rep) (t : x.time ≤ Thermal.horizon P)
    (m : x.Mild P rep F) (i : ι) :
    (x.root.view (x.cell.x i)).heat (roof (fun j => (x.tip j).view (x.cell.x i))) 1 ≤
      exp (x.time/2 + P/2) + 1 := by
  classical
  apply (heat_cover _ _ (fun j => (x.tip j.val).view (x.cell.x i))
    (Set.rangeFactorization (rep i)) s.frac_pos s.slack_pos (by ring)).trans
  apply add_le_add
  · apply s.hi t
    apply (Finset.sum_le_sum (fun j _ => m.hi i j.val)).trans
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (s.labels i) (exp_pos _).le
  · apply s.lo t
    apply (Finset.sum_le_sum (fun j _ => m.lo i j)).trans
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right s.count_le (exp_pos _).le

variable [Fintype ι] [Nonempty ι] (api : AdmitEstimates p)
include api

private lemma Mild.ceiling_admit (s : Size P rep) (g : x.Good P rep)
    (t : x.time ≤ Thermal.horizon P)
    (m : x.Mild P rep F) {G : BS (B ⊗ᵣ x.a)} (a : Admit p x.cell G) :
    x.bill G ≤ exp (x.time/2 + P/2) + 1 :=
  (heat_le_of_call (api.compare _ _ a g.root x.tip_ok)).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => m.sector s t i)

lemma ceiling (s : Size P rep) :
    ∃ δ > (0:ℝ), ∀ {base v}, Frontier base p P rep v δ → Ceiling base p P rep v := by
  obtain ⟨δ, d, stable⟩ := heat_roof_stability R (Fin N) (exp (4 * Thermal.horizon P))
  refine ⟨δ,d,?_⟩
  intro base v frontier x g e t A F m u
  obtain ⟨B,G,a,h⟩ := frontier g e t u
  rw [← bill_pad x F B]
  refine le_trans ?_ (s.absorb x.time_nonneg)
  refine le_trans ?_ (add_le_add_left (m.ceiling_admit api s g t (a.widen A)) _)
  apply stable
  · rw [Shot.d_see]; exact h
  · intro j; rw [Shot.d_see]; exact h
  · intro j
    simp only [BS.pad, Shot.mv_see, Shot.widen_see, heat_mv]
    rw [BS.widen, BS.widen, heat_mv, heat_tensor, zero_heat, one_mul]
    exact (m.pair j).trans (exp_le_exp.mpr (by linarith))

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
