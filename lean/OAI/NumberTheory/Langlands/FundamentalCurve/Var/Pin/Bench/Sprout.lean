module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Mesh
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Up

/-!
Ready benches can be profitably refined.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

namespace Bench

variable {b : Bench L} (h : b.Ready)

include h

theorem sprout {B T D : ℝ} (hD : 1 ≤ D) (hB : 0 < B) (hT : 0 < T)
    {V : L} (hV : b.finite V) (C : L)
    (p : ℝ) {t : J → ℝ} (ht : ∀ j, 0 ≤ t j) {K : J → L} (hk : ∀ j, b.reg (K j))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (F : FlagChain L n), b.Branches F D B T V C p t K ε := by
  let a := (∑ j, t j) + T * (2 + 1/B)
  have ha : 0 < a := by
    have := Finset.sum_nonneg (s := Finset.univ) (fun j _ => ht j)
    unfold a
    positivity
  obtain ⟨_,f⟩ := h.fits hB C
  obtain ⟨n,F,m⟩ := exists_bin f (h.finite.tilt hB.le C).ne (div_pos he ha)
  refine ⟨_, F, branches h m hV hT hB hD p ht hk ?_⟩
  apply le_of_eq
  calc
    _ = a * (ε/a) := by dsimp only [a]; ring
    _ = _ := mul_div_cancel₀ _ ha.ne'

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
