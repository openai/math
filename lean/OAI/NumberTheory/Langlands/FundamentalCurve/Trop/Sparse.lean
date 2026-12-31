module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Alpha
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System.Spanned
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.ManyUnits.Interpolation
import Mathlib.Tactic.Linarith

/-!
# Sparse growth

The gain of a sparsely generated sequence of systems grows at most
with slope the low of a system bounding each step. In particular
for coordinatewise powers of any given tuple the exact slope follows.

For a pencil (two generators), one gets the upper bound even with
sparse generation required only at the final step. In other words,
all sparse subsystems of a pencil power.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

open Filter Topology _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
variable {r : ℕ}

public lemma ManyUnits.spanned (h : ManyUnits k R) {X : System k R} (hx : X.Spanned r) :
    ∃ u : Fin r → Rˣ, Submodule.span k (Set.range fun i => (u i : R)) = X.sub := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨u,-,hu⟩ := h.unit_seq X v hv
  exact ⟨_,hu _ Fin.val_injective⟩

lemma sparse_aux (h : ManyUnits k R) (f : System k R → ℝ)
    (hf : ∀ X Y, f (X ⊔ Y) ≤ f X + f Y)
    (c : ℝ) (hc : ∀ u, f (single k u) ≤ c)
    {Y : System k R} (hy : Y.Spanned r) (hr : 0 < r) :
    f Y ≤ r * c := by
  have : Nonempty (Fin r) := ⟨⟨_,hr⟩⟩
  obtain ⟨u,hu⟩ := h.spanned hy
  let v (i) := single k (u i)
  have eq : Finset.univ.sup' Finset.univ_nonempty v = Y := by
    apply eq_of_forall_ge_iff
    intro Z
    rw [Finset.sup'_le_iff, le_def Y Z, ← hu, Submodule.span_le, Set.range_subset_iff]
    simp only [v, single_le, Finset.mem_univ, forall_true_left, SetLike.mem_coe]
  have aux (s : Finset (Fin r)) (hs : s.Nonempty) : f (s.sup' hs v) ≤ s.card * c := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hc (u a)
    | cons a s h hs ih =>
      rw [Finset.sup'_cons hs, Finset.card_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm (_ * c)]
      exact (hf ..).trans (add_le_add (hc _) ih)
  simpa [eq] using aux _ Finset.univ_nonempty

namespace LatticeData

variable {L : Type*} [Lattice L]
variable (w : LatticeData k R L)

public lemma gain_act_le (X : System k R) {Y} (hy : Y.Spanned r) (hr : 0 < r) (A : L) :
    w.gain X (w.act Y A) - w.low X ≤ r * (w.gain X A - w.low X) := by
  refine sparse_aux w.manyUnits (fun Z => w.gain X (w.act Z A) - w.low X)
    (fun P Q => ?_) _ (fun u => ?_) hy hr
  · rw [sup_act]
    linarith [w.gain_lattice X (w.act P A) (w.act Q A),
      w.low_le X (w.act P A ⊓ w.act Q A)]
  · rw [act_single,gain_perm]

lemma delta_nonneg (A B : L) : 0 ≤ w.δ A B :=
  sub_nonneg.mpr (w.mono le_sup_left)

lemma delta_lower (A B : L) : w.deg B - w.deg A ≤ w.δ A B :=
  sub_le_sub_right (w.mono le_sup_right) _

public lemma δ_act_le {X : System k R} (hx : X.Spanned r) (hr : 0 < r) (A B : L) :
    w.δ (w.act X A) (w.act X B) ≤ r * w.δ A B := by
  refine sparse_aux w.manyUnits (fun Y => w.δ (w.act Y A) (w.act Y B))
    (fun P Q => ?_) _ (fun u => ?_) hx hr
  · rw [sup_act,sup_act]
    exact (le_add_of_nonneg_left (w.delta_nonneg _ _)).trans (w.δ_lattice ..)
  · rw [act_single,act_single,δ_perm]

public lemma gain_compare {X : System k R} (hx : X.Spanned r) (hr : 0 < r) (A B : L) :
    w.gain X A ≤ w.gain X B + w.δ A B + r * w.δ B A := by
  have h := (w.delta_lower _ _).trans (w.δ_act_le hx hr B A)
  unfold gain
  linarith [w.delta_lower A B]

variable [Nonempty L]

lemma near_min (X : System k R) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∀ Y, Y.Spanned r → w.gain X (w.act Y B) ≤ w.low X + ε := by
  have hr' : 0 < (r : ℝ) := by positivity
  obtain ⟨B,hB⟩ : ∃ B, w.gain X B < w.low X + ε / r :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (div_pos hε hr'))

  refine ⟨B,fun Y hy => ?_⟩
  rw [← sub_lt_iff_lt_add', lt_div_iff₀' hr'] at hB
  linarith [w.gain_act_le X hy hr B]

public lemma gain_sparse (X : System k R) (Y : ℕ → System k R)
    (hy : ∀ n, Y (n+1) ≤ X * Y n) (hr : 0 < r) (hs : ∀ n, (Y n).Spanned r)
    (A : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n, w.gain (Y n) A ≤ C + n * (w.low X + ε) := by
  obtain ⟨B,hB⟩ := w.near_min X hr hε
  have H n : w.gain (Y n) B ≤ w.gain (Y 0) B + n * (w.low X + ε) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply (w.gain_mono (hy n) B).trans
      rw [gain_mul, Nat.cast_succ]
      linarith [hB _ (hs n)]
  refine ⟨w.gain (Y 0) B + w.δ A B + r * w.δ B A, fun n => ?_⟩
  linarith [H n, w.gain_compare (hs n) hr A B]

public lemma tendsto_gain_sparse (X : System k R) (Y : ℕ → System k R)
    (hy : ∀ n, Y (n+1) ≤ X * Y n) (hr : 0 < r) (hs : ∀ n, (Y n).Spanned r)
    (ht : ∀ n, (Y n).term = n • X.term) (A : L) :
    Tendsto (fun n => w.gain (Y n) A / n) atTop (𝓝 (w.low X)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply hc.trans_le
    rw [le_div_iff₀' (by positivity : 0 < (n : ℝ))]
    have h := w.low_le (Y n) A
    rwa [← alpha_term, ht, map_nsmul, alpha_term, nsmul_eq_mul] at h
  · intro c hc
    obtain ⟨ε,hε,hc'⟩ : ∃ ε > 0, w.low X + ε < c :=
      ⟨(c - w.low X) / 2, by linarith, by linarith⟩
    obtain ⟨C,hC⟩ := w.gain_sparse X Y hy hr hs A hε
    obtain ⟨m,hm⟩ := exists_nat_gt (C / (c - (w.low X + ε)))
    filter_upwards [eventually_gt_atTop m] with n hn
    have hnp : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le m).trans_lt hn
    have hi := hm.trans (show (m : ℝ) < n by exact_mod_cast hn)
    rw [div_lt_iff₀ (sub_pos.mpr hc')] at hi
    rw [div_lt_iff₀ hnp]
    linarith [hC n]

omit [Nonempty L] in
public lemma gain_diminish {X : System k R} (hx : X.Spanned 2) (A : L) :
    w.gain X (w.act X A) ≤ w.gain X A := by
  obtain ⟨f,hf⟩ := w.manyUnits.spanned hx
  let u := f 0
  let v := f 1
  have eq (C : L) : w.act X C = w.perm u C ⊔ w.perm v C := by
    apply eq_of_forall_ge_iff
    intro D
    rw [w.act_le_gens f hf, sup_le_iff, Fin.forall_fin_two]
  let B := w.act X A
  have h : w.perm u (w.perm v A) ≤ w.perm u B ⊓ w.perm v B := by
    apply le_inf
    · apply (w.perm u).monotone
      exact le_sup_right.trans (eq A).ge
    · rw [← perm_mul, mul_comm, perm_mul]
      apply (w.perm v).monotone
      exact le_sup_left.trans (eq A).ge
  change w.deg (w.act X B) - w.deg B ≤ w.deg B - w.deg A
  rw [eq B]
  linarith [w.mono h, w.modular (w.perm u B) (w.perm v B),
    w.shift u (w.perm v A) B, w.shift v A B]

omit [Nonempty L] in
public lemma gain_pencil_pow {X : System k R} (hx : X.Spanned 2) (n : ℕ) (A : L) :
    w.gain (X ^ n) A ≤ n * w.gain X A := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, gain_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ((ih _).trans
      (mul_le_mul_of_nonneg_left (w.gain_diminish hx A) (by positivity))) _

public lemma gain_pencil_sparse {X : System k R} (hx : X.Spanned 2) (Z : System k R)
    (hr : 0 < r) (A : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (n : ℕ) (Y : System k R), Y.Spanned r → Y ≤ X^n * Z →
      w.gain Y A ≤ C + n * (w.low X + ε) := by
  obtain ⟨s,hs,hz⟩ := Z.exists_spanned
  obtain ⟨B,hB⟩ := w.near_min X hs hε
  refine ⟨w.gain Z B + w.δ A B + r * w.δ B A, fun n Y hy h => ?_⟩
  have h₁ := w.gain_mono h B
  rw [gain_mul] at h₁
  have h₂ := (w.gain_pencil_pow hx n (w.act Z B)).trans
    (mul_le_mul_of_nonneg_left (hB Z hz) (by positivity))
  linarith [w.gain_compare hy hr A B]

end LatticeData

variable {ι : Type*} [Finite ι]

omit [Finite ι] in
public lemma full_tuple_pow (x : ι → R) (h : Ideal.span (Set.range x) = ⊤) (n : ℕ) :
    Ideal.span (Set.range fun i => x i ^ n) = ⊤ := by
  change Ideal.span (Set.range ((· ^ n) ∘ x)) = ⊤
  rw [Set.range_comp]
  exact Ideal.span_pow_eq_top _ h n

variable [Nonempty ι]

public lemma of_tuple_pow (x : ι → R) (h) (n : ℕ) :
    of_tuple k (fun i => x i ^ n) (full_tuple_pow x h n) = n • of_tuple k x h := by
  let := Fintype.ofFinite ι
  apply ext_exp
  intro t
  rw [map_nsmul, WithZero.exp_nsmul, exp_eval_of_tuple, exp_eval_of_tuple]
  simp_rw [map_pow]
  apply le_antisymm
  · exact Finset.sup_le fun i hi =>
      pow_le_pow_left₀ zero_le (Finset.le_sup (f := fun i => t.val (x i)) hi) _
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (fun i => t.val (x i))
  rw [e]
  exact Finset.le_sup (f := fun i => t.val (x i) ^ n) hi

public lemma LatticeData.tendsto_gain_tuple {L : Type*} [Lattice L] [Nonempty L]
    (w : LatticeData k R L) (x : ι → R) (h) (A : L) :
    Tendsto (fun n =>
      w.gain (System.of_tuple k (fun i => x i ^ n) (full_tuple_pow x h n)) A / n)
        atTop (𝓝 (w.low (System.of_tuple k x h))) := by
  let := Fintype.ofFinite ι
  refine w.tendsto_gain_sparse _ _ (fun n => ?_) Fintype.card_pos
    (fun n => spanned_tuple ..) (fun n => ?_) A
  · rw [System.le_def, System.sub_mul, sub_of_tuple, sub_of_tuple, sub_of_tuple,
      Submodule.span_le, Set.range_subset_iff]
    intro i
    rw [pow_succ']
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self _))
      (Submodule.subset_span (Set.mem_range_self _))
  · rw [term_of_tuple, term_of_tuple, of_tuple_pow]

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
