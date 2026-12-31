module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Backdrop.Bases
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Backdrop.Dealer
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Test.Miss
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.MarkBasic
import OAI.NumberTheory.Langlands.FinLaw.Uniform

/-!
# Detector MI margin on separated competitors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {ι B : Type} [Fintype ι] [AddCommGroup B] {M : Lab finiteKit}
  {D : ALab finiteKit} {p : PatchKit ι B M}

namespace Detect

open Backdrop

def ratio (A : ℝ) := max 1 A * Real.exp 2

def pack (d : ℕ) : ℝ := 128 ^ d

/-- Lower bound for the product miss probability. -/
def margin (d : ℕ) (A : ℝ) :=
  Real.exp (-(pack d * 2 * (ratio A * pack d)))

lemma margin_pos (d : ℕ) (A : ℝ) : 0 < margin d A := Real.exp_pos _

variable {d : ℕ} {A σ : ℝ}
  {D' : ALab finiteKit}
  {a : Backdrop p D} {b : Backdrop p D'}
  {Λ : Lab finiteKit} {c : b.Cast Λ} {h : p.Round σ}
  (t : Placement (a.dealer h)) (s : b.Arena) (u : Placement c)

include t u in
private lemma slots [Subsingleton B]
    (thin : p.b.L ^ 2 * (2 * p.b.δ) ≤ 1)
    (vol : a.J.J0.vol ≤ A * b.J.J.vol) :
    (Nat.card a.Index : ℝ) ≤ ratio A * Nat.card s.cells := by
  have := a.pm.mark.lattice0
  have := b.pm.mark.lattice
  have ap : 0 < max 1 A := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have pos := Finset.prod_pos (s := Finset.univ) (fun i _ => p.msg.valid.pos i)
  have v : volumeTerm p.m a.J.J0 ≤ Real.log (max 1 A) + volumeTerm p.m b.J.J := by
    unfold volumeTerm
    have vp := IsML.vol_pos b.J.J
    rw [← Real.log_mul ap.ne' (div_pos vp pos).ne']
    refine Real.log_le_log (div_pos (IsML.vol_pos _) pos) ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (vol.trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) vp.le)) pos.le
  have cp : 0 < (Nat.card s.cells : ℝ) := by exact_mod_cast Nat.card_pos
  unfold ratio
  rw [← Real.log_le_log_iff (by exact_mod_cast Nat.card_pos) (by positivity),
    Real.log_mul (by positivity) cp.ne', Real.log_mul ap.ne' (by positivity), Real.log_exp]
  linarith [(abs_le.mp t.count).2, (abs_le.mp (s.count u)).1]

/-- Hit slot vs cell given a particular period choice. -/
def hit (q : t.Q) (n : p.box.Noise) (i : a.Index) (j : s.cells) (l : a.pool) : Prop :=
  Reach b.J.J (10 * σ) (t.forecastBase q i + l.val) (s.base n j)

/-- Miss condition. -/
def blank (q : t.Q) (n : p.box.Noise) (j : s.cells) : Set a.table :=
  {v | ∀ i, ¬ hit t s q n i j (v i)}

include u in
lemma prob_blank [Subsingleton B]
    (dim : Nat.card ι ≤ d) (thin : p.b.L ^ 2 * (2 * p.b.δ) ≤ 1)
    (sep : Separated a.J.J0 b.J.J A p.R σ)
    (q : t.Q) (n : p.box.Noise) :
    margin d A ≤
      (FinLaw.unif s.cells).expect fun j => (FinLaw.unif a.table).prob (blank t s q n j) := by
  have := a.pm.mark.lattice0
  have pk : 0 ≤ pack d := by unfold pack; positivity
  refine Test.avoid (hit t s q n) (by positivity : 0 ≤ pack d * 2) pk
    ?_ ?_ (slots t s u thin sep.vol)
  · intro i j
    unfold pack
    have k : Nat.card a.pool ≤ (128 ^ Nat.card ι * 2) * Nat.card {l // ¬hit t s q n i j l} :=
      overlap h.pos p.msg.pos sep _ _
    exact_mod_cast k.trans (show _ ≤ (128 ^ d * 2)* _ by gcongr)
  · intro i l
    unfold pack
    have k : Nat.card {j // hit t s q n i j l} ≤ 128 ^ Nat.card ι :=
      packing h.pos _ _ (s.space h n)
    exact_mod_cast k.trans (pow_le_pow_right₀ (by decide) dim)

/-- Actual joint hit, off the two risk tails. -/
lemma actual {v : M.prod t.P} {w : M.prod u.P} (agree : v.1 = w.1)
    (hv : t.debt v < 1) (hw : u.risk w < 1) (n : p.box.Noise) :
    t.draw v ∉ blank t s (t.note v) n (s.cell u n w) := by
  intro bad
  apply bad (t.slot v)
  have l : Reach b.J.J (3 * σ) (p.m.m w.1)
      (t.forecastBase (t.note v) (t.slot v) + (t.draw v (t.slot v)).val) :=
    ⟨0, b.J.J.zero_mem, by rw [Prod.fst_zero, sub_zero, ← agree]; exact t.locate hv⟩
  obtain ⟨z, hz, k⟩ := l.symm.chain (s.locate u h n hw)
  exact ⟨z, hz, k.trans (by linarith [h.pos])⟩

open FinLaw

variable {C : Lab finiteKit}

abbrev res := (Price.extend t.scope u.P).rest

def test (n : C → p.box.Noise) :
    Set (res t u × (C.prod s.cells)) :=
  {x | x.1.1.1.1 ∈ blank t s x.1.1.1.2 (n x.2.1) x.2.2}

abbrev joint (C : Lab finiteKit) :=
  C.prod ((M.prod u.P).prod t.P)

abbrev left (v : joint t u C) : M.prod t.P := (v.2.1.1, v.2.2)
abbrev right (v : joint t u C) : M.prod u.P := v.2.1

abbrev observe (C : Lab finiteKit) : Piece (joint t u C) (res t u) :=
  (Price.extend t.scope u.P).compl.comp (.snd ..)

def risk (b : Budget) := b.ε + (3 * b.δ + b.L * b.δ)

private lemma joint_le (n : C → p.box.Noise)
    (j : Piece (joint t u C) (C.prod s.cells))
    (eq : ∀ v, j v = (v.1, s.cell u (n v.1) (right t u v))) :
    (unif _).prob {v | (observe t u C v, j v) ∈ test t s u n} ≤ risk p.b := by
  let U := unif (joint t u C)
  have fee :
      U.expect (fun v => t.debt (left t u v) + u.risk (right t u v)) ≤ risk p.b := by
    rw [expect_add]
    refine le_trans ?_ (add_le_add t.debt_small u.risk_small)
    change (unif (C × ((M × u.P) × t.P))).expect _ +
      (unif (C × ((M × u.P) × t.P))).expect _ ≤
      (unif (M × t.P)).expect _ + (unif (M × u.P)).expect _
    simp only [left, right, unif_prod, expect_prod, expect_const];exact le_rfl
  rw [prob_def]
  refine le_trans ?_ fee
  apply U.expect_mono
  intro v _
  have ha := t.debt_pos (left t u v)
  have hb := u.risk_pos (right t u v)
  by_cases mem : (observe t u C v, j v) ∈ test t s u n
  · rw [Set.indicator_of_mem (by exact mem)]
    rw [eq] at mem
    by_contra! low
    exact actual t s u (v := left t u v) (w := right t u v) rfl (by linarith) (by linarith) (n v.1) mem
  rw [Set.indicator_of_notMem (by exact mem)]
  exact add_nonneg ha hb

lemma challenge [Subsingleton B]
    (dim : Nat.card ι ≤ d) (thin : p.b.L ^ 2 * (2 * p.b.δ) ≤ 1)
    (risk_le : risk p.b ≤ margin d A / 4)
    (sep : Separated a.J.J0 b.J.J A p.R σ) :
    s.Challenge u t.scope (margin d A / 8) := by
  intro C n j eq
  have high : margin d A ≤ (unif _).prob (test t s u n) :=
    Test.extend (fun q c => blank t s q (n c))
      (fun q c => prob_blank t s u dim thin sep q _) _ _
  apply le_trans _ (Test.miss (observe t u C) j (test t s u n))
  linarith [joint_le t s u n j eq]

end Detect
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
