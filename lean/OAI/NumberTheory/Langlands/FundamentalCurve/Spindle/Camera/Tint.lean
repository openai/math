module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Carousel
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Splice
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Peel
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll.ScrollEnergy

/-!
# Printed fee
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]


open Reactor MeasureTheory
namespace Camera
variable (a : Camera U Λ H)

abbrev background (w i) := (a.spool w i).s.g ⊤

lemma backdrop (w c i) :
    ((a.spool w i).s.col c).g ⊤ = (Fintype.card c.pos : ℝ) • a.background w i := by
  induction c with
  | zero => rw [n_zero,Nat.cast_zero,zero_smul, Col.sbZero ⊤ ⊥, bZero]
  | one => rw [oneG,n_one,Nat.cast_one,one_smul]
  | plus c d ih jh =>
    have b := (a.spool_good w i).board
    have k := b.plusG (b.col c).top (b.col d).top
    rw [ih,jh, ← add_smul, show Sb.prod ⊤ ⊤ = ⊤ by ext; simp] at k
    simpa only [n_plus,Nat.cast_add] using k

lemma pair_back (w v i) : a.background (w.pair v) i =
    Matrix.fromBlocks (a.background w i) 0 0 (a.background v i) := by
  have b := (a.spool_good w i).board
  have d := (a.spool_good v i).board
  simpa [Sb.rk_top,a.spool_size] using! b.block d b.top d.top

lemma mean (w c i) (hc : (Fintype.card c.pos : ℝ) ≠ 0) :
    (a.roll w c i).mean = a.background w i := by
  rw [Sleeve.mean,a.size]
  erw [a.backdrop]
  exact inv_smul_smul₀ hc _

lemma income (b : Beam M U w J) (c i K A) :
    (a.pre b c i).deg K A = M.eval (((a.spool w i).s.col c).g K) (a.aim b A i) -
      rk K * M.eval (a.background w i) (a.aim b A i) := by
  rw [pre,Sleeve.Lined.income]
  by_cases hc : (Fintype.card c.pos : ℝ) = 0
  · have : rk K = 0 := le_antisymm ((rk_mono le_top).trans_eq (by rw [Sb.rk_top,a.size,hc])) (rk_nonneg _)
    rw [this,zero_mul,zero_mul]; rfl
  · rw [a.mean _ _ _ hc]; rfl

lemma top_pre (b : Beam M U w J) (c i) :
    (a.pre b c i).deg ⊤ = 0 := by
  ext A
  simp [income,Sb.rk_top,a.size,a.backdrop,M.smul_eval]

lemma free_pre (b : Beam M U w J) (c i K) (h : Print.Ideal (a.spool w i).s c K) :
    (a.pre b c i).reg K ∧ (a.pre b c i).deg K = 0 := by
  refine ⟨h.1,?_⟩
  obtain ⟨k,e,d⟩ := h.2
  ext A
  simp [income,e,d,a.spool_size,M.smul_eval,background]

open LeafBox

abbrev shine (p : Phase M w) (u i) := M.square (a.ray (still U p) i u)

lemma stamp (p : Phase M w) (x i k) (h : a.mass w i k ≠ 0) :
    M.eval ((a.spool w i).μ k) (a.shine p x i) - M.eval (a.background w i) (a.shine p x i) =
      ∑ j, quad ((a.label w i k).2 j) (x ∘ atRow j) := by
  induction w with
  | leaf =>
    have e : a.shine p x i = slotSq M (a.band i) (x ∘ atRow ()) := by
      change M.square (a.send (Drift.still p) x i) = _
      erw [a.leaf,wave_sq]
      change (1:ℝ)^2 • _ = _
      rw [one_pow,one_smul]
      rfl
    have m : (a.row i).mean = a.background .leaf i := by
      rw [Sleeve.mean,a.unit,inv_one,one_smul]; rfl
    have b : (a.row i).F.mass k ≠ 0 := by
      simpa [a.mass_leaf, Sleeve.prob, a.unit] using h
    rw [e, ← m]
    change _ = ∑ j : Unit, quad (standard (a.g i k)) (x ∘ atRow (w := .leaf) j)
    rw [Fintype.sum_unique,quad_std,a.fair.labels i k b,M.sub_eval]
    rfl
  | pair w v ih jh =>
    obtain ⟨k,l⟩ := k
    erw [a.mass_pair w v i k l] at h
    specialize ih (p ∘ Sum.inl) (x ∘ Tree.fst) k (left_ne_zero_of_mul h)
    specialize jh (p ∘ Sum.inr) (x ∘ Tree.snd) l (right_ne_zero_of_mul h)
    rw [a.pair_back]
    change M.eval (Matrix.fromBlocks ((a.spool w i).μ k) 0 0 ((a.spool v i).μ l)) (a.shine p x i) - _ =
      ∑ j : w.pos ⊕ v.pos, quad ((a.label (w.pair v) i (toLex (k,l))).2 j) (x ∘ atRow (w := w.pair v) j)
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· - ·)
      (eval_block ((a.spool w i).μ k) ((a.spool v i).μ l) (a.shine p x i))
      (eval_block (a.background w i) (a.background v i) (a.shine p x i))).trans
        ((add_sub_add_comm ..).trans (congrArg₂ (· + ·) ih jh))

lemma printed (p : Phase M w) (i k) (h : a.mass w i k ≠ 0) (A) :
    M.eval ((a.spool w i).μ k) (a.aim (canvas U p) A i) -
      M.eval (a.background w i) (a.aim (canvas U p) A i) =
        (a.label w i k).print A := by
  unfold aim
  rw [← M.focus_sym,← print_sym]
  apply test_induction (p := fun Z => M.eval _ (M.focus _ Z) - M.eval _ (M.focus _ Z) = (a.label w i k).print Z)
  · intro X Y x y
    simp only [map_sub,← x,← y]; ring
  · intro b x
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · rw [M.focus_probe,print_zero]
      exact a.stamp _ _ _ _ h
    · simp [print_one]

lemma label_fee (p : Phase M w) (c i j) (h : (a.chain w c i).mass j ≠ 0) (A) :
    a.θ (canvas U p) c i j A = (a.placard w c i j).print A := by
  have g := h
  rw [a.size_mass] at g
  rw [θ,pre,(a.lined ..).amount _ _ h, a.mean _ _ _ (left_ne_zero_of_mul g)]
  erw [(a.dial w c i).slope (a.good w c i) h]
  exact a.printed _ _ _ (right_ne_zero_of_mul g) _

lemma label_fee' (p : Phase M w) (f : w.channel → J) (c i j)
    (h : (a.chain w c i).mass j ≠ 0) (A) :
    a.θ (settings U p f) c i j A = (a.placard w c i j).print (cutback f A) := by
  rw [← a.θ_format,a.label_fee _ _ _ _ h]

lemma high_fee (p : Phase M w) (c i) (u : a.fields w c i) (A) :
    (a.high (canvas U p) c i).deg u A = (a.low (canvas U p) c i).deg u A +
      ∑ j, rk (u j) * (a.placard w c i j).print A := by
  rw [high,low,Sleeve.Lined.high_d]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (a.chain w c i).mass j = 0
  · have : rk (u j) = 0 := le_antisymm ((rk_mono le_top).trans_eq h) (rk_nonneg _)
    simp [this]
  exact congrArg (rk (u j) * ·) (a.label_fee _ _ _ _ h _)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
