module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bin

/-!
Bench refinement notation, rank/fee calculations.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}
variable {J : Type} [Fintype J]

section
variable (F : FlagChain L n)

lemma project_dist (V C : L) :
    ∑ i, rdist (project F i V) (project F i C) ≤ rdist V C := by
  rw [rdist_eq, ← F.sum_rk_cut, ← F.sum_rk_cut, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [rdist_eq]
  exact sub_le_sub (rk_mono (sup_le (RankIcc.cut_mono _ le_sup_left)
      (RankIcc.cut_mono _ le_sup_right)))
    (rk_mono (le_inf (RankIcc.cut_mono _ inf_le_left) (RankIcc.cut_mono _ inf_le_right)))

omit [CutOK L] in
lemma rank_meet (i) (C : L) (x : F.Cell i) :
    rk (x ⊓ project F i C) = rk (x.val ⊓ C) - rk (F.lo i ⊓ C) := by
  have e : x.val ⊓ (C ⊓ F.hi i ⊔ F.lo i) = x.val ⊓ C ⊔ F.lo i := by
    rw [← inf_sup_assoc_of_le _ x.lower, ← inf_assoc,
      inf_eq_left.mpr (inf_le_left.trans x.upper)]
  rw [RankIcc.rk_eq, RankIcc.val_inf, project, RankIcc.val_cut, e]
  have k := rk_sup_add_rk_inf (x.val ⊓ C) (F.lo i)
  rw [inf_comm _ (F.lo i), ← inf_assoc, inf_eq_left.mpr x.lower] at k
  linarith

end

/-- The covariance loss on one parent-child pair. -/
def toll (D m x y : ℝ) := m * (x^2 / D - x*y)

namespace Bench

variable (b : Bench L) (F : FlagChain L n)

def branch (i) : Bench (F.Cell i) where
  finite := cellP b.finite _
  h := trim F b.h i
  reg := cellP b.reg _
  v := trim F b.v i

def loss (D : ℝ) (i) := toll D (F.mass i) (rate F b.h i) (rate F b.v i)

/-- Tilt before centering. -/
def raised (B : ℝ) (C x : L) := b.v x + fee B C x

lemma cell_raised (B : ℝ) (C : L) (i) (x : F.Cell i) :
    cellD (b.raised B C) (F.le i) x =
      cellD b.v (F.le i) x + fee B (project F i C) x := by
  simp only [cellD, raised, fee, rank_meet]
  ring

lemma inc_raised (B : ℝ) (C : L) (i) :
    inc F (b.raised B C) i = inc F b.v i + B * rk (project F i C) := by
  simpa only [fee, top_inf_eq] using! b.cell_raised F B C i ⊤

lemma tilt_branch (B : ℝ) (C : L) (i) :
    (b.branch F i).tilt B (project F i C) = trim F (b.raised B C) i := by
  funext x
  simp only [tilt, branch, trim, rate, cell_raised, inc_raised, fee, FlagChain.rk_top_cell]
  ring

structure Ready : Prop where
  extends_cut : ∀ {x}, b.reg x → b.finite x
  vertical : ∃ D, Fits b.reg b.v D
  centered : b.v ⊤ = 0
  live : b.w ≠ ∞
  horizontal : GoodRaw b.finite b.h

def cost (D B T : ℝ) (V C : L) (p : ℝ) (t : J → ℝ) (K : J → L) :=
  (T + rangeCost p t + D * B) * rdist V C +
    (rk (⊤ : L) * rangeCost p t ^ 2 - ∑ j, t j * b.v (K j)) / B

structure Branches (D B T : ℝ) (V C : L) (p : ℝ) (t : J → ℝ) (K : J → L)
    (ε : ℝ) : Prop where
  leg : ∀ k, b.reg (F.cut k)
  pos : ∀ i, 0 < F.mass i
  fin : ∀ i, (b.branch F i).w ≠ ∞
  budget :
    D^2 * ∑ i, (b.branch F i).w.toReal - 2*D * ∑ i, b.loss F D i ≤
      D^2 * (4 * b.w.toReal + 6 * B^2 * rk (⊤ : L))
  net :
    B * b.gain t K p V - D * b.w.toReal - B * b.cost D B T V C p t K ≤
      ∑ i, b.loss F D i +
      B * ∑ i, (b.branch F i).pin T (project F i V) (project F i C) -
      T * ∑ i, (b.branch F i).residual B (project F i C) + ε

variable {b}

omit [CutOK L] in
lemma Ready.good (h : b.Ready) : GoodRaw b.reg b.v := by
  obtain ⟨_,f⟩ := h.vertical
  exact rawFits f

omit [CutOK L] in
lemma Ready.finite (h : b.Ready) : FiniteFuel b.reg b.v := ⟨h.good.toIsRaw,h.live⟩

lemma Ready.fits (h : b.Ready) {B : ℝ} (hB : 0 < B) (C) :
    ∃ D, Fits b.reg (b.raised B C) D := by
  obtain ⟨_,f⟩ := h.vertical
  exact ⟨_, f.tilt hB.le C⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench
