module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# A small rectangle

Approximate tangent-space argument in measured abelian categories
with ℚ-linear structure: If a pencil has near maximal rank at a,
then b maps ker(a) into range(a) up to small error, quantitatively.
We only need integer scalar variables. We use this elementary
lemma rather than full rotor Hall when clearing a bank of its
auxiliary.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle

open scoped Ac

variable {C : Ac} [Abel C] {X Y : C}

section

variable (a b : Mor X Y)

omit [Abel C] in
lemma w_comp {Z : C} (u : Mor Z X) (n : ℕ) :
    u ≫ₐ (n • a) = n • (u ≫ₐ a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Mor.seq_add, ih, succ_nsmul]

omit [Abel C] in
lemma w_scale (n : ℕ) :
    (n • aid X) ≫ₐ a = n • a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Mor.add_seq, ih, Mor.aid_seq, succ_nsmul]

noncomputable def span : ℕ → Sb X
  | 0 => ⊥
  | n+1 => span n ⊔ (n • a + b).ker

lemma span_le (n : ℕ) : span a b n ≤ (b ≫ₐ a.range.proj).ker := by
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [span]
    refine sup_le ih ?_
    have : (n • a + b) ≫ₐ a.range.proj = b ≫ₐ a.range.proj := by
      rw [Mor.add_seq, ← w_scale, Mor.seq_assoc, Mor.seq_range_proj, Mor.seq_zero, zero_add]
    rw [← this]
    exact Mor.ker_le_seq ..

variable [QLinear C]

lemma span_push (m : ℕ) {n} (h : n ≤ m) :
    (m • a + b).push (span a b n) = a.push (span a b n) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span, Mor.push_sup, Mor.push_sup, ih (by omega)]
    congr 1
    obtain ⟨k,hk,rfl⟩ : ∃ k > 0, m = k+n := ⟨m-n,by omega,by omega⟩
    let S := (n • a + b).ker
    have eq (f : Mor X Y) : f.push S = (S.incl ≫ₐ f).range := by
      rw [Mor.range_seq, Sb.range_incl]
    have zero : S.incl ≫ₐ (n • a + b) = 0 :=
      Mor.le_ker_iff.mp le_rfl
    rw [eq, eq, add_nsmul, add_assoc, Mor.seq_add, zero, add_zero,
        w_comp, ← w_scale,
        (QLinear.isIso_nsmul_aid _ _ hk).epic.range_seq]

variable [Measured C]

public theorem tangent {δ : ℝ} (near : ∀ n : ℕ,
    (len C).rk (n • a + b) ≤ (len C).rk a + δ) :
    (len C).rk (a.ker.incl ≫ₐ b ≫ₐ a.range.proj) ≤ δ := by
  let err := (len C).sb ((b ≫ₐ a.range.proj).push a.ker)
  rw [(len C).rk_incl_seq]
  change err ≤ δ
  have bound (n : ℕ) : n * (err - δ) ≤ (len C).sb (span a b n) := by
    induction n with
    | zero => simp [span]
    | succ n ih =>
      rw [Nat.cast_succ, span]
      have h := (len C).sb_push_add (n • a + b) (span a b n)
      rw [span_push a b n le_rfl] at h
      have mono : span a b n ⊓ a.ker ≤ a.ker ⊓ (b ≫ₐ a.range.proj).ker :=
        le_inf inf_le_right (inf_le_left.trans (span_le ..))
      unfold err at *
      linarith only [ih, near n, h,
        (len C).sb_mono mono,
        (len C).sb_push_add a (span a b n),
        (len C).sb_push_add (b ≫ₐ a.range.proj) a.ker,
        (len C).ker_add_rk a,
        (len C).ker_add_rk (n • a + b),
        (len C).modular (span a b n) (n • a + b).ker]
  by_contra! p
  obtain ⟨n,hn⟩ := exists_nat_gt (len C X / (err - δ))
  exact (div_lt_iff₀ (sub_pos.mpr p)).mp hn |>.not_ge ((bound n).trans ((len C).sb_le _))

end

variable [QLinear C] [Measured C]

/-- If all images of K by a family of maps closed under addition have
length at most r, shrink K by at most r; then all images land in a
common cut of length at most r, up to δ. -/
public theorem through {ι : Type*} [Nonempty ι] (K : Sb X) (f : ι → Mor X Y)
    (add : ∀ i j, ∃ k, f k = f i + f j)
    {r} (h : ∀ i, (len C).rk (K.incl ≫ₐ f i) ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : Sb X, L ≤ K ∧ (len C).sb K - r ≤ (len C).sb L ∧
      ∃ V : Sb Y, (len C).sb V ≤ r ∧
        ∀ i, (len C).rk (L.incl ≫ₐ f i ≫ₐ V.proj) ≤ δ := by
  let g := fun i => (len C).rk (K.incl ≫ₐ f i)
  obtain ⟨i,hi⟩ : ∃ i, (⨆ i, g i) - δ < g i := by
    by_contra! p
    linarith only [ciSup_le p,hδ]
  let a := K.incl ≫ₐ f i
  refine ⟨K.incl.push a.ker,?_,?_,a.range,h i,?_⟩
  · exact (K.incl.push_le_range _).trans K.range_incl.le
  · rw [(len C).sb_push_monic K.incl_monic]
    have := (len C).ker_add_rk a
    change len C K.obj - _ ≤ _
    have low : (len C).rk a ≤ r := h i
    linarith only [this, low]
  · intro j
    rw [(len C).rk_incl_seq, ← Mor.seq_push, ← Mor.seq_assoc, ← (len C).rk_incl_seq]
    apply tangent
    intro n
    obtain ⟨k,hk⟩ : ∃ k, f k = n • f i + f j := by
      induction n with
      | zero => exact ⟨j,by simp⟩
      | succ n ih =>
        obtain ⟨k,hk⟩ := ih
        rw [succ_nsmul', add_assoc, ← hk]
        exact add i k
    unfold a
    rw [← w_comp, ← Mor.seq_add, ← hk]
    have bd : BddAbove (Set.range g) := ⟨r,by rintro _ ⟨k,rfl⟩; exact h k⟩
    change g k ≤ g i + δ
    linarith only [le_ciSup bd k,hi]

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Rectangle
