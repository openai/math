module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.VarReal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.VarPinned
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.Support
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Propagate
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Positive

/-!
# The projected real rectangular axiom
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Entangle
open scoped Matrix.Norms.Elementwise

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}

private structure View {j : Type} [Fintype j] (p : (j → ℝ) →ₗ[ℝ] M.Probe ι)
    (c : Chart L j) : Prop where
  reg : c.reg = K.reg
  read (U X) : c.deg U X = K.d (M.focus p X) U

namespace View

variable {K} {j : Type} [Fintype j] {p : (j → ℝ) →ₗ[ℝ] M.Probe ι} {c : Chart L j}
  (v : View K p c) (G : FlagChain L n)
include v

local notation "F" => M.focus p

private lemma theta (X i) : c.θ G i X = K.slope G (F X) i := by
  simp [K.slope_eq, Chart.θ, v.read]

private lemma g_sees : SeesSym (c.g G) := by
  intro X Y
  simp [Chart.g_apply, v.theta]

private lemma w (X) : c.w X = fuel K.reg (K.d (F X)) := by
  simp [Chart.w, v.reg]
  congr 1; exact funext (fun _ => v.read ..)

private lemma probe_cost {i} (h : (K.mean G i).IsHermitian)
    (a b : Fin 2) (x y : j → ℝ) :
    M.cost (K.mean G i) (F (probe a x)) (F (probe b y)) ≤
      c.θ G i (probe a x) * c.θ G i (probe b y) -
      (if a = b then M.kappa a * (c.θ G i (mix a x y) * c.θ G i (mix a x y)) else 0) := by
  simp only [v.theta, slope]
  have e : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases e a with rfl|rfl <;> rcases e b with rfl|rfl
  · simp only [ite_eq_left, M.focus_mix, M.focus_probe, M.cost_square h, ModeAlg.kappa]
    have e : M.eval (K.mean G i) (M.dyad (p x) (p y)) = M.theta (M.mix (K.mean G i) (p x) (p y)) := by
      rw [← h.eq, ← M.eval_conjTranspose, M.conjTranspose_dyad, M.eval_dyad, h.eq]
    rw [map_smul,map_add,e,M.eval_dyad,smul_eq_mul,← two_mul,inv_mul_cancel_left₀ (by norm_num)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (by rw [← sq]; apply M.theta_sq_le_normSq) (inv_nonneg.mpr M.a_pos.le)) _
  all_goals simp [ModeAlg.cost]

private lemma paid_le (l : K.Laws) (hg : K.regular G)
    {X Y} (hx : X ∈ tests j) (hy : Y ∈ tests j) :
    K.paid G (F X) (F Y) ≤ c.g G X Y - cross M.kappa (c.g G) X Y := by
  let P : Form (Test j) := ⟨fun X Y => K.paid G (F Y) (F X), {
    sym := fun _ _ => K.paid_sym ..
    add := by simp [K.paid_add]
    smul := by simp [K.paid_smul]
  }⟩
  have he (A B) : P A B = K.paid G (F A) (F B) := K.paid_sym ..
  have hs : SeesSym P := by intro A B; simp [he]
  rw [← he, ← sub_nonneg]
  refine SeesSym.nonneg (((v.g_sees G).sub (sees_cross _ _)).sub hs) ?_ hx hy
  intro a b x y
  rw [Form.sub_app, Form.sub_app, cross_probe, Chart.g_apply, Chart.g_apply, he,
    sub_nonneg]
  apply (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (v.probe_cost G (l.mean_herm hg i) a b x y) (G.mass_nonneg i))).trans
  by_cases e : a = b
  · rw [ite_eq_left e, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => le_of_eq ?_)
    rw [ite_eq_left e]
    ring
  · simp [e]

private lemma gW (X) : c.gW G X = ∑ i, K.gross G (F X) i := by
  unfold Chart.gW
  rw [v.reg, show c.d X = K.d (F X) from funext (fun _ => v.read ..)]
  rfl

variable [CutOK L] (l : K.Laws)
include l

private lemma var_formula (hg : K.regular G) {X} (hx : M.PD (F X)) (hf : c.gW G X ≠ ∞) :
    K.variance G (F X) ≠ ∞ ∧
    (K.variance G (F X)).toReal = (c.gW G X).toReal - c.g G X X := by
  obtain ⟨D,hD⟩ := l.fits hx
  rw [v.gW, ENNReal.sum_ne_top] at hf
  have hv := (hg.variance_finite hD.toOn).mpr (fun i => hf i (Finset.mem_univ _))
  refine ⟨hv, ?_⟩
  rw [hg.variance_real hD.toOn hv, v.gW, Chart.g_apply, ENNReal.toReal_sum hf]
  simp [v.theta, sq, Finset.sum_sub_distrib]

private theorem ax [EnergyTheory.{0}] {A} (ha : K.Bounded A) (hp : K.Pinned)
    (full : M.Full p) (hc : c.Closed)
    (E : Form (Test j)) (he : ∀ X Y, E X Y = K.e (F X) (F Y)) :
    AX c M.kappa E := by
  apply EnergyTheory.criterion
  exact {
    coeff := fun b => by
      unfold ModeAlg.kappa; split
      · exact ⟨inv_pos.mpr M.a_pos, inv_le_one_of_one_le₀ M.one_le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    sym := by simp [he]
    finite := fun X hx => by rw [v.w]; exact (l.finite ha (M.psd_focus p hx)).ne
    closed := hc
    propagate := by
      intro n G hg X hx hf Y hy
      rw [Chart.IsGrade,v.reg] at hg
      have h := full.pd_focus hx
      obtain ⟨_,hC⟩ := l.propagate hp h (M.psd_focus p (interior_subset hy))
      rw [v.gW, ENNReal.sum_ne_top]
      exact fun i _ => ((hC G hg (v.var_formula G l hg h hf).1).1 i).ne
    bound := by
      intro X hx Y hy
      have h := full.pd_focus hx
      obtain ⟨C,hC⟩ := l.propagate hp h (M.psd_focus p (interior_subset hy))
      refine ⟨C, fun G hg hf => ?_⟩
      rw [Chart.IsGrade,v.reg] at hg
      obtain ⟨hv,heq⟩ := v.var_formula G l hg h hf
      rw [← heq, he]
      apply le_trans _ (hC G hg hv).2
      have := v.paid_le G l hg (interior_subset hx) (interior_subset hy)
      unfold deficit
      linarith only [this]
  }

end View
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons
public section

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable [Abel N] [Measured N] [LengthComplete C]
variable {S : Stage M N C} {H : S.Horizons} {hl : S.Laws}

/-- The rectangular real-energy axiom in every full frame, from
the horizontal comparison room laws. -/
theorem Pinned.realAX [Entangle.EnergyTheory.{0}] (hp : H.Pinned hl) : S.RealAX hl := by
  intro j σ _ _ w E r hr Z s p hfull
  choose h hh using H.total w E
  have v : (H.kite hl s hh).View p (S.chart hl s p) := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_,ha,_⟩ := H.kite_bound hl s hh
  exact v.ax (H.kite_laws hl s hh) ha (fun _ => hp hr s (hh _)) hfull
    (S.closed_chart hl s p hfull) _ (fun _ _ => rfl)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons
