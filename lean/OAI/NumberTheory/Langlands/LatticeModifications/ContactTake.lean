module

public import OAI.NumberTheory.Langlands.LatticeModifications.Frac
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Around
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Taking a prescribed piece of the stock

Delete (for use by the meters) a chosen fraction of workers
in each color column from the marked core of a patch. Leave
a prescribed positive fraction if present with strict headroom.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter

namespace WorkerSet

private def left (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => if left x n ≤ (2^(n+1))⁻¹ then left x n else left x n - (2^(n+1))⁻¹

public lemma exists_width_endless {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    ∃ w : WorkerSet, w.width = x ∧ (0 < x → ∀ n, ∃ k ≥ n, w k) := by
  let w (i) := decide (¬ left x i ≤ (2^(i+1))⁻¹)
  let f (i : ℕ) : ℝ := if w i then (2^(i+1))⁻¹ else 0
  have part n : ∑ i ∈ Finset.range n, f i = x - left x n := by
    induction n with
    | zero => simp [left]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, left]
      simp only [f,w,decide_eq_true_eq,ite_not]
      split <;> ring

  have b n : 0 ≤ left x n ∧ left x n ≤ (2^n)⁻¹ := by
    induction n with
    | zero => simp [left,h,h']
    | succ n ih =>
      rw [left,pow_succ,mul_inv]
      split_ifs with hn <;> constructor <;> linarith only [hn,ih.1,ih.2]
  have t : Tendsto (left x) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).inv_tendsto_atTop
      (fun n => (b n).1) (fun n => (b n).2)
  have tail (h : 0 < x) (n : ℕ) : ∃ k ≥ n, w k := by
    have pos (i : ℕ) : 0 < left x i := by
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [left]; split_ifs with hi
        · exact ih
        · exact sub_pos.mpr (not_le.mp hi)
    by_contra! no
    obtain ⟨i,hi,lt⟩ := ((eventually_ge_atTop n).and (t.eventually <|
      gt_mem_nhds (pos n))).exists
    refine (show left x i < left x n from lt).ne ?_
    clear lt
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have e : left x i ≤ _ := not_not.mp <| fun g => no i hi <| decide_eq_true g
      rw [left, ite_eq_left e, ih]
  refine ⟨w, ?_, tail⟩
  change (∑' i, f i) = x
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro i; unfold f; split <;> positivity)]
  simpa only [part, sub_zero] using ((tendsto_const_nhds (x := x)).sub t)

public lemma exists_width {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) :
    ∃ w : WorkerSet, w.width = x :=
  (exists_width_endless h h').imp fun _ => And.left
end WorkerSet

@[expose] public section
namespace Link.Patch
variable {F : Type} [Field F] [NumberField F]
 {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
 {I : Type*} {y : ℕ → S.QuakeShape}

/-- Only columns to delete from. -/
def active (L : Patch l) := L.face.filter (0 < L.width ·)

/-- Delete workers from all active columns by factor `f` on target widths.
We name the retained reserve, so the deleted workers are its complement. -/
structure Deletion (L : Patch l) (r : Station I l y) (A : Badges) (δ f : ℝ) where
  core : Badges
  keep : Reserve
  sub : core ⊆ A
  act : ∀ b ∈ core, b.col ∈ L.active
  micro : ∀ b ∈ core, ∀ a ∈ core, ∀ i, r.micro i b = r.micro i a
  color : ∀ b ∈ core, dist (r.s0.color b.col) (L.color b.col) ≤ δ
  outside : ∀ b, b ∉ core → keep b = ⊤
  gross : ∀ a ∈ L.active,
    (1-δ) * L.width a ≤
      ∑ b ∈ core.filter (·.col = a), (r.x b).width
  deleted : ∀ a ∈ L.active,
    ∑ b ∈ core.filter (·.col = a), (r.x b).width * (1 - WorkerSet.width (keep b)) =
      f * L.width a
  paid : ∀ b ∈ core, WorkerSet.width (keep b) < 1
  endless : ∀ b, 0 < WorkerSet.width (keep b) → ∀ n, ∃ k ≥ n, keep b k
  safe : ∀ b, 1 - f / (1-δ) ≤ WorkerSet.width (keep b)

variable {L : Patch l} {r : Station I l y} {A : Badges} {d δ f : ℝ}

lemma Around.delete (h : L.Around d δ r A) (hf : 0 < f) (hf' : f ≤ 1-δ) :
    Nonempty (L.Deletion r A δ f) := by
  obtain ⟨B,sub,micro,color,bound⟩ := h.stock
  have hp := lt_of_lt_of_le hf hf'
  let C := B.filter fun b => b.col ∈ L.active
  have cb : C ⊆ B := Finset.filter_subset _ _
  have ca b (hb : b ∈ C) : b.col ∈ L.active := (Finset.mem_filter.mp hb).2
  let w a := ∑ b ∈ C.filter (·.col = a), (r.x b).width
  have gross a (ha : a ∈ L.active) : (1-δ) * L.width a ≤ w a := by
    have he : C.filter (·.col = a) = B.filter (·.col = a) := by
      ext b
      simp only [C, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2 ▸ ha⟩,h.2⟩⟩
    unfold w; rw [he,Finset.sum_filter]
    exact bound a (Finset.mem_filter.mp ha).1
  have pos a (ha : a ∈ L.active) : 0 < w a :=
    lt_of_lt_of_le (mul_pos hp (Finset.mem_filter.mp ha).2) (gross a ha)
  have portion a (ha : a ∈ L.active) :
      f * L.width a / w a ∈ Set.Ioc 0 (f / (1-δ)) := by
    refine ⟨div_pos (mul_pos hf (Finset.mem_filter.mp ha).2) (pos a ha), ?_⟩
    rw [div_le_div_iff₀ (pos a ha) hp, mul_assoc,mul_comm (L.width _)]
    exact mul_le_mul_of_nonneg_left (gross a ha) hf.le
  have exists_w b :
      ∃ k : WorkerSet, (b ∉ C → k = ⊤) ∧
        (0 < WorkerSet.width k → ∀ n, ∃ i ≥ n, k i) ∧
        (b ∈ C → 1 - k.width = f * L.width b.col / w b.col) := by
    by_cases hb : b ∈ C
    · obtain ⟨h₁,h₂⟩ := portion _ (ca b hb)
      obtain ⟨k,hk,wk⟩ := WorkerSet.exists_width_endless
        (sub_nonneg.mpr (h₂.trans ((div_le_one hp).mpr hf'))) (sub_le_self 1 h₁.le)
      exact ⟨k,fun h => (h hb).elim,fun h => wk (hk ▸ h),fun _ => by rw [hk,sub_sub_cancel]⟩
    · exact ⟨⊤,fun _ => rfl, fun _ n => ⟨n,le_rfl,rfl⟩,fun h => (hb h).elim⟩
  choose k hk endless dw using exists_w
  exact ⟨{
    core := C
    keep := k
    sub := cb.trans sub
    act := ca
    micro := fun b hb a ha => micro b (cb hb) a (cb ha)
    color := fun b hb => color b (cb hb)
    outside := hk
    gross := gross
    deleted := by
      intro a ha
      have hz : w a * (f * L.width a / w a) = f * L.width a :=
        mul_div_cancel₀ _ (pos a ha).ne'
      refine Eq.trans ?_ hz
      conv_rhs => lhs; unfold w
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨hm,rfl⟩ := Finset.mem_filter.mp hb
      rw [dw b hm]
    paid := fun b hb => sub_pos.mp (dw b hb ▸ (portion _ (ca b hb)).1)
    endless := endless
    safe := by
      intro b
      by_cases hb : b ∈ C
      · rw [sub_le_comm, dw b hb]; exact (portion _ (ca b hb)).2
      · rw [hk b hb,WorkerSet.width_top]; exact sub_le_self _ (div_nonneg hf.le hp.le)
  }⟩

end Link.Patch
end
end OAI.NumberTheory.Langlands.LatticeModifications
