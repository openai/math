module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite.Fuel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Cell calculus for both axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}

variable [CutOK L] (G : FlagChain L n)

omit [CutOK L] in
lemma slope_eq (Y i) :
    K.slope G Y i = (G.mass i)⁻¹ * (K.d Y (G.hi i) - K.d Y (G.lo i)) := by
  simp [slope, mean, Pin.Room.mean, room, d, M.smul_eval, M.sub_eval]

omit [CutOK L] in
lemma total_eq (Y i) : K.total G Y i = G.mass i * K.slope G Y i := by
  change K.d Y (G.hi i) - K.d Y (G.lo i) = _
  rw [K.slope_eq]
  rcases (G.le i).eq_or_lt with e|e
  · simp [e]
  · rw [← mul_assoc, mul_inv_cancel₀ (G.mass_pos.mpr e).ne', one_mul]

/-- Regularity predicate on a cell. -/
def rc (i : Fin n) (U : G.Cell i) := K.reg U.val

def gross (Y) (i) := fuel (K.rc G i) (K.cell G Y i)

/-- Vertical variance. -/
def variance (Y) := (K.room 0).w G Y

lemma variance_sum (Y) :
    K.variance G Y = ∑ i, about (K.rc G i) (K.cell G Y i) (K.slope G Y i) := rfl

/-- Raw horizontal quantities on cells. -/
def valid (x) (i : Fin n) (U : G.Cell i) := K.h x U.val ≠ ⊥

def hc (x) (i : Fin n) (U : G.Cell i) :=
  (K.h x U.val).toReal - (K.h x (G.lo i)).toReal

/-- Horizontal variance. -/
def hvar (x) := (K.room x).wH G

lemma hvar_sum (x) :
    K.hvar G x = ∑ i, about (K.valid G x i) (K.hc G x i) (K.slope G (M.square x) i) := rfl

/-- Euler correction. -/
def paid (X Y) := ∑ i, G.mass i * M.cost (K.mean G i) X Y
def deficit (X Y) := K.e X Y - K.paid G X Y

variable {K G} {Y : M.Sq ι} {D : Degree L}

omit [CutOK L] in
lemma Laws.mean_herm (l : K.Laws) (hg : K.regular G) (i) :
    (K.mean G i).IsHermitian :=
  ((l.herm (hg _)).sub (l.herm (hg _))).smul (by rfl)

omit [CutOK L] in
lemma Laws.hon (l : K.Laws) (x) : On K.reg (K.d (M.square x)) (K.h x) :=
  ⟨l.bot, l.top, l.agree x⟩

omit [CutOK L] in
lemma Laws.fits (l : K.Laws) (hy : M.PD Y) : ∃ D, Fits K.reg (K.d Y) D := by
  obtain ⟨D,a,b⟩ := l.closed hy
  exact ⟨D, ⟨l.bot,l.top,(a _)⟩, b _⟩

omit [CutOK L] in
lemma regular.ends (hg : K.regular G) (hd : On K.reg (K.d Y) D) : ∀ i, D (G.cut i) ≠ ⊥ :=
  fun i => hd.finite (hg i)

lemma regular.piece (hg : K.regular G) (hd : On K.reg (K.d Y) D) (i) :
    On (K.rc G i) (K.cell G Y i) (piece G D (hg.ends hd) i) :=
  hd.slice (G.le i) (hg _) (hg _)

lemma regular.fit (hg : K.regular G) (hd : Fits K.reg (K.d Y) D) (i) :
    Fits (K.rc G i) (K.cell G Y i) (Slide.piece G D (hg.ends hd.toOn) i) :=
  hd.slice (G.le i) (hg _) (hg _)

lemma regular.variance_finite (hg : K.regular G) (hd : On K.reg (K.d Y) D) :
    K.variance G Y ≠ ∞ ↔ ∀ i, K.gross G Y i ≠ ∞ := by
  simp only [variance_sum, ENNReal.sum_ne_top, Finset.mem_univ, forall_true_left]
  exact forall_congr' fun i => about_ne_top (hg.piece hd i).isRaw _

lemma regular.variance_real (hg : K.regular G) (hd : On K.reg (K.d Y) D)
    (hf : K.variance G Y ≠ ∞) :
    (K.variance G Y).toReal =
      ∑ i, ((K.gross G Y i).toReal - G.mass i * (K.slope G Y i)^2) := by
  have hi := (hg.variance_finite hd).mp hf
  rw [variance_sum] at hf ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf)]
  exact Finset.sum_congr rfl fun i _ =>
    about_mean (hg.piece hd i).isRaw (hi i) (G.rk_top_cell i) (K.total_eq G Y i)

omit [CutOK L] in
lemma Laws.hends (l : K.Laws) (hg : K.regular G) (x) : ∀ i, K.h x (G.cut i) ≠ ⊥ :=
  hg.ends (l.hon x)

lemma Laws.fit (l : K.Laws) (hg : K.regular G) (x i) :
    Fits (K.valid G x i) (K.hc G x i) (piece G (K.h x) (l.hends hg x) i) :=
  (fitsRaw (K.h x)).slice (G.le i) (l.hends hg x _) (l.hends hg x _)

lemma Laws.hvar_finite (l : K.Laws) (hg : K.regular G) (x) :
    K.hvar G x ≠ ∞ ↔ ∀ i, (piece G (K.h x) (l.hends hg x) i).energy ≠ ∞ := by
  simp only [hvar_sum, ENNReal.sum_ne_top, Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  rw [about_ne_top (l.fit hg x i).isRaw, (l.fit hg x i).energy]

lemma Laws.hvar_real (l : K.Laws) (hg : K.regular G) (x)
    (hf : K.hvar G x ≠ ∞) :
    (K.hvar G x).toReal = residual G (K.h x) (l.hends hg x) (K.slope G (M.square x)) := by
  have hi := (l.hvar_finite hg x).mp hf
  rw [hvar_sum] at hf ⊢
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hf)]
  apply Finset.sum_congr rfl
  intro i _
  specialize hi i
  rw [(l.fit hg x i).energy] at hi ⊢
  apply about_mean (l.fit hg x i).isRaw hi (G.rk_top_cell i)
  rw [← (l.fit hg x i).total, (hg.piece (l.hon x) i).total]
  exact K.total_eq ..

/-- Weak estimate, in compact notation. -/
def Weak (K : Kite M ι L) (G : FlagChain L n) (Y : M.Sq ι) (x) :=
  (K.room x).Weak G Y

omit [CutOK L] in
lemma weak_iff {x} :
    K.Weak G Y x ↔ K.hvar G x ≠ ∞ ∧
      (K.hvar G x).toReal ≤
        M.a ^ 2 * (K.variance G Y).toReal - 2 * M.a * K.deficit G (M.square x) Y :=
  Iff.rfl

section
omit [CutOK L]
variable (K G)

lemma paid_sym (X Y) : K.paid G X Y = K.paid G Y X := by
  simp [paid, M.cost_comm]

lemma paid_add (X Y Z) : K.paid G X (Y + Z) = K.paid G X Y + K.paid G X Z := by
  simp [paid, M.cost_add, mul_add, Finset.sum_add_distrib]

lemma paid_smul (X Y) (r : ℝ) : K.paid G X (r • Y) = r * K.paid G X Y := by
  simp only [paid, M.cost_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {K}

lemma Laws.deficit_sym (l : K.Laws) (X Y) : K.deficit G X Y = K.deficit G Y X := by
  rw [deficit, l.e_sym, K.paid_sym]; rfl

lemma Laws.deficit_add (l : K.Laws) (X Y Z) :
    K.deficit G X (Y + Z) = K.deficit G X Y + K.deficit G X Z := by
  simp [deficit, l.e_add, K.paid_add]; ring

lemma Laws.deficit_smul (l : K.Laws) (X Y) (r : ℝ) :
    K.deficit G X (r • Y) = r * K.deficit G X Y := by
  simp [deficit, l.e_smul, K.paid_smul, mul_sub]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
