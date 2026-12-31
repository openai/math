module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Range

/-!
# Low endpoint for calibrated flag
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {y : Fin (n+1) → ℝ} {η δ : ℝ}

/-- Rates attained by the table at tolerance η. -/
def Table.Afloat (F : Table T n) (B : Book g ι m) (Y : M.Sq ι)
    (y : Fin (n+1) → ℝ) (η : ℝ) :=
  ∀ j, B.Walk (F.cut j) Y (η - y j)

lemma Table.Afloat.lower (h : F.Afloat B Y y η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, t*(y j-η) ≤ F.volume (B.turn Y t) j - F.volume B.X j := by
  rw [eventually_all]
  intro j
  filter_upwards [Book.walk_iff.mp (h j)] with t ht
  rw [← neg_le_neg_iff,neg_sub, ← mul_neg,neg_sub]
  exact ht

lemma Arc.Legal.mass_bot [SurfaceTheorem] (p : D.Legal m X) :
    D.mass (⊥ : Rule m E) X = 0 := by
  obtain ⟨_,_,h⟩ := p.exists_at
  rw [h.weight p .bot,Rule.weight_bot]

namespace Permit

variable [SurfaceTheorem] [PriceTheorem]
variable (a : Permit P b K A Y B T income) (bo : OnBox B V T Y income k R)
  (sh : F.Shows (b.dn ∘ P.view B) G) (pR : 0 ≤ R)
include a bo sh pR

lemma low (pη : 0 < η) (sm : (1 + 5*R)*η ≤ δ)
    (bot : y 0 = 0) (top : y (Fin.last n) = K.d Y ⊤)
    (walk : F.Afloat B Y y η)
    {p} (hx : ‖x‖ ≤ R) (hp : Box R p) (lo : ∀ i, p i ≤ -(A * ‖x‖^2 + 1)) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
    K.e (M.square x) Y - Kite.sales y p - δ ≤ (F.path V B Y k R h x p - K.W G x p) / h := by
  have hs : (K.h x).profit (-(A * ‖x‖^2)) = (K.h x).total - (-(A * ‖x‖^2))*rk (⊤ : L) := by
    rw [a.support.neg x,neg_mul]; ring
  have base : K.W G x p = income 0 x - Kite.sales (F.volume B.X) p := by
    rw [← a.zero bo sh pR hx hp,Table.path,B.turn_zero]
    exact (a.venue bo hx).low sh pR hp hs (fun i => by linarith [lo i])
  filter_upwards [a.earned x η pη,a.width η pη,walk.lower,a.staged bo,self_mem_nhdsWithin]
    with h inc w lower s (ph : 0 < h)
  rw [base,le_div_iff₀' ph,Table.path]
  have term : F.volume (B.turn Y h) (Fin.last n) - F.volume B.X (Fin.last n)
      ≤ h*(y (Fin.last n)+η) := by
    rw [Table.volume,Table.volume,F.top,top]
    linarith only [(abs_le.mp w).2]
  have botvol {X} (p : D.Legal m X) : F.volume X 0 = 0 := by
    rw [Table.volume,F.bot]
    exact p.mass_bot
  have bound := sales_walk _ _ _ hp pR ph.le pη.le bot (botvol B.legal)
    (botvol (B.turn_legal a.pd.psd ph.le)) lower term
  linarith only [bound,inc,(s x hx).gross F pR hp,mul_le_mul_of_nonneg_left sm ph.le]

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
