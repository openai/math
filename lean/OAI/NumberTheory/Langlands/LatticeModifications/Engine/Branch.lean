module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Bounds

/-!
# Branch of a job

One meter tree, launched at a recut. Distinguished ("lit") branches
serve to repel in a masked color; shallow levels are then marked.
All levels through the given depth are used for pricing, even on lit branches.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine
open Real MeterTree

namespace Bounds

variable (g : Bounds) (pair run : Bool)

abbrev tree : MeterTree := ⟨g.b, if run then g.N else 0, pair⟩

lemma tree_le : (g.tree pair run).N ≤ g.N := by unfold tree; cases run <;> simp

lemma tree_one (h : run = true) : 1 ≤ (g.tree pair run).N := by
  simpa [tree, h] using g.tick

lemma size : Fintype.card (g.tree pair run).Row ≤ g.shadow := by
  apply le_trans _ g.rows
  have h := (Nat.cast_le (α := ℝ)).mpr (rows_card_le (g.tree pair run))
  push_cast at h
  refine h.trans ?_
  rw [pow_add]
  refine mul_le_mul ?_ ?_ (by norm_num) (by positivity)
  · have := Nat.cast_nonneg (α := ℝ) g.b
    refine (pow_le_pow_right₀ (by linarith) (g.tree_le pair run)).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · nlinarith [Nat.cast_nonneg (α := ℝ) g.b]

end Bounds

private lemma loads_diff (T : MeterTree) {q : ℝ} (hq : (T.B:ℝ)+1 < q) :
    load T.b q T.pair true - T.loads q T.N =
    (Fintype.card T.Lane * (T.B:ℝ) / (q - (T.B+1))) * (((T.B:ℝ)+1)/q)^T.N := by
  let a := (T.B:ℝ)+1
  let r := Fintype.card T.Lane * (T.B:ℝ)
  have x : load T.b q T.pair true = 1 + r / (q-a) := by
    simp [load, r, a, MeterTree.B]
  rw [loads_eq q le_rfl, x]
  change 1+r/(q-a) - (1+r*q⁻¹*∑ n : Fin T.N, (a*q⁻¹)^n.val)
    = r/(q-a)*(a/q)^T.N
  have qp : 0 < q := lt_trans (by positivity) hq
  have d : 0 < q-a := sub_pos.mpr hq
  rw [← div_eq_mul_inv a]
  generalize T.N = N
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, pow_succ, mul_add, ← add_assoc, ← sub_sub]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    generalize (a/q)^n = z
    field_simp
    ring

namespace Bounds

variable (g : Bounds) (pair run : Bool)

private lemma den {x : ℝ} (hx : 10*(2*g.b+1:ℝ) ≤ x) :
    (Fintype.card (Lane pair) * (2*g.b:ℝ)/(x-(2*g.b+1))) ∈ Set.Icc 0 (1/4) := by
  have hb := Nat.cast_nonneg (α := ℝ) g.b
  have hm : (Fintype.card (Lane pair):ℝ) ≤ 2 := by cases pair <;> norm_num [card_lane]
  have d : 0 < x-(2*g.b+1) := by linarith
  exact ⟨by positivity, (div_le_iff₀ d).mpr (by nlinarith)⟩

lemma load_interval_aux {x : ℝ} (hx : 10*(2*g.b+1:ℝ) ≤ x) :
    load g.b x pair run ∈ Set.Icc 1 (5/4) := by
  obtain ⟨a, b⟩ := g.den pair hx
  unfold load
  split
  · constructor <;> linarith
  · exact ⟨le_rfl, by norm_num⟩

lemma wide_q : 10*(2*g.b+1:ℝ) ≤ g.q := by linarith [g.wide', g.q_large]

lemma load_interval : load g.b g.q pair run ∈ Set.Icc 1 (5/4) :=
  g.load_interval_aux pair run g.wide_q

lemma loads_gap_aux {x : ℝ} (hx : 10*(2*g.b+1:ℝ) ≤ x) :
    let T := g.tree pair run
    load g.b x pair run - T.loads x T.N ∈ Set.Icc 0 (2⁻¹ ^ g.N) := by
  cases run
  · simp [tree, load, loads_eq x le_rfl]
  have hb := Nat.cast_nonneg (α := ℝ) g.b
  have hx' : 0 < x := by linarith
  intro T
  rw [show load _ _ _ _ = load T.b x T.pair true from rfl,
      loads_diff T (by push_cast; linarith)]
  push_cast
  obtain ⟨a, b⟩ := g.den pair hx
  refine ⟨mul_nonneg a (by positivity), mul_le_of_le_one_left ?_ ?_ |>.trans ?_⟩
  · positivity
  · exact b.trans (by norm_num)
  · exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hx').mpr (by linarith)) _

lemma loads_gap :
    let T := g.tree pair run
    load g.b g.q pair run - T.loads g.q T.N ∈ Set.Icc 0 (2⁻¹ ^ g.N) :=
  g.loads_gap_aux pair run g.wide_q

end Bounds

structure Branch (g : Bounds) (pair run : Bool) where
  root : ℝ
  lit : Bool
  inRange : root ∈ Set.Icc 0 (g.N:ℝ)
  lit_ok : lit = true → pair = false ∧ run = true ∧ root ≤ 1

namespace Branch

variable {g : Bounds} {pair run : Bool}
local notation "T" => g.tree pair run

variable (z : Branch g pair run)

def recut (x : (T).Pool) := z.root + (T).level x * log g.q

lemma recut_mem (x : (T).Pool) : z.recut x ∈ Set.Icc 0 g.R := by
  constructor
  · exact add_nonneg z.inRange.1 (mul_nonneg (by positivity) g.log_pos.le)
  · exact le_trans (add_le_add z.inRange.2 (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((level_le x).trans (g.tree_le pair run))) g.log_pos.le)) g.range

lemma root_le : z.root ≤ g.R :=
  z.inRange.2.trans g.span

def mark (i : (T).Row) : Bool := z.lit && decide ((T).level i.1 ≤ 1)

def stripe (i : (T).Row) : ℕ :=
  if z.lit then (T).level i.1 else (T).tier i + 2

lemma mark_iff (i : (T).Row) : z.mark i = true ↔ z.lit = true ∧ (T).level i.1 ≤ 1 := by simp [mark]

lemma mark_iff_stripe (i : (T).Row) : z.mark i = true ↔ z.stripe i ≤ 1 := by
  rw [mark_iff, stripe]
  split
  · simp [*]
  · simp [*]

lemma recut_mark {i : (T).Row} (h : z.mark i = true) :
    z.recut i.1 ≤ 1 + log g.q := by
  obtain ⟨l, n⟩ := (z.mark_iff i).mp h
  exact add_le_add (z.lit_ok l).2.2 (mul_le_of_le_one_left g.log_pos.le (by exact_mod_cast n))

lemma stripe_bound (i : (T).Row) : z.stripe i ≤ g.s ^ (0.25:ℝ) := by
  apply le_trans _ g.levels
  suffices z.stripe i ≤ 2*g.N+4 by exact_mod_cast this
  have := g.tree_le pair run
  rw [stripe]
  split
  · have := level_le i.1; omega
  · have := tier_le i; omega

lemma stripe_mono {i j : (T).Row} (lt : (T).tier i < (T).tier j) : z.stripe i < z.stripe j := by
  unfold stripe
  split
  case isTrue h =>
    rw [tier, tier, lane_eq (z.lit_ok h).1 i.2, lane_eq (z.lit_ok h).1 j.2] at lt
    omega
  omega

private lemma stripe_sum (l : z.lit = true) (f : ℕ → ℝ) :
    ∑ i, f (z.stripe i) = ∑ x, f ((T).level x) := by
  simp only [Fintype.sum_prod_type, stripe, l, ite_true]
  exact Finset.sum_congr rfl fun _ _ => sum_unary (z.lit_ok l).1 _

lemma mark_sum (l : z.lit = true) (w : ℝ) :
    ∑ i, (if z.mark i then w else 0) = (2*g.b+1:ℝ)*w := by
  have h := g.tree_one pair run (z.lit_ok l).2.1
  simp only [mark_iff_stripe]
  rw [z.stripe_sum l (fun n => if n ≤ 1 then w else 0)]
  rw [← Finset.sum_filter, pools_sum_short (fun _ => w) h]
  have : Fintype.card (T).Lane = 1 := (card_lane pair).trans (ite_eq_right (by simp [(z.lit_ok l).1]))
  simp [this]
  ring

lemma first_sum (l : z.lit = true) (w : ℝ) :
    ∑ i, (if z.mark i then (if z.stripe i = 0 then w else 0) else 0) = w := by
  simp only [mark_iff_stripe]
  rw [z.stripe_sum l (fun n => if n ≤ 1 then (if n = 0 then w else 0) else 0),
    Fintype.sum_option]
  simp

end Branch
end OAI.NumberTheory.Langlands.LatticeModifications.Engine
