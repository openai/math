module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FractionalShift

/-! # Basic phase identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open scoped Alphabet

variable {A : Arena} {X Y S R Q : Type} {l u : ℝ}

lemma dist_reread [Alphabet X] (hl : l ≤ u)
    {f : X → S} {g : X → R} (r : Refines f g) :
    dist (reread A l u f) (reread A l u g) ^ 2 =
      (u-l)^2 * (shannon f - shannon g) :=
  (by rw [reread, reread, dist_shift_shift]; exact A.dist_read_of_refines r (sub_nonneg.mpr hl))

lemma reread_congr [Alphabet X] (hl : l ≤ u)
    {f : X → S} {g : X → R} (r : Refines f g) (s : Refines g f) :
    reread A l u f = reread A l u g := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_reread hl r, shannon_eq r s, sub_self, mul_zero]

lemma run_reread [Alphabet X] [Alphabet Y] (hl : l ≤ u) (e : X ≃ Y) (f : X → S) :
    run e (reread A l u f) = reread A l u (f ∘ e.symm) := by
  rw [reread, run_shift, run_read _ _ _ (sub_nonneg.mpr hl)]; rfl

lemma reread_pack [Alphabet X] [Alphabet Y] (hl : l ≤ u)
    (f : X → S) (g : Y → R) :
    reread A l u f ⊠ reread A l u g = reread A l u (Prod.map f g) := by
  rw [reread, reread, ← shift_pack, ← read_pair _ _ _ (sub_nonneg.mpr hl)]; rfl

lemma reread_const [Alphabet X] (hl : l ≤ u) (c : S) :
    reread A l u (fun _ : X => c) = A.anchor X l := by
  have e := A.dist_read_sq (fun _ : X => c) (sub_nonneg.mpr hl) le_rfl
  rw [shannon_const, mul_zero, sq_eq_zero_iff, dist_eq_zero, read_zero] at e
  rw [reread, e, shift_anchor, zero_add]

lemma reread_id [Alphabet X] (hl : l ≤ u) : reread A l u (@id X) = A.anchor X u := by
  rw [reread, read_id _ _ (sub_nonneg.mpr hl), shift_anchor, sub_add_cancel]

namespace Meter.Laws

variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll) [Alphabet Q]
include h

lemma packRight (u : ℝ) (a : A X) (b : A Y) (p : Y → Q → ℂ) :
    m.fee u (a ⊠ b) (fun xy q => p xy.2 q) = m.fee u b p := by
  have f := h.fee_run u (Equiv.prodComm ..) (a ⊠ b) (fun xy q => p xy.1 q)
  rw [show run (Equiv.prodComm ..) (a ⊠ b) = _ from run_swap ..,
    h.pack_left] at f
  exact f.symm

lemma toneLeft (u : ℝ) (a : A X) (b : A Y) (z : X → ℂ) (w : Q → ℂ) :
    m.fee u (a ⊠ b) (tone (fun xy => z xy.1) w) = m.fee u a (tone z w) :=
  h.pack_left u a b (tone z w)

lemma toneRight (u : ℝ) (a : A X) (b : A Y) (z : Y → ℂ) (w : Q → ℂ) :
    m.fee u (a ⊠ b) (tone (fun xy => z xy.2) w) = m.fee u b (tone z w) :=
  h.packRight u a b (tone z w)

lemma toneRun (u : ℝ) (e : X ≃ Y) (a : A X) (z : Y → ℂ) (w : Q → ℂ) :
    m.fee u (run e a) (tone z w) = m.fee u a (tone (z ∘ e) w) :=
  h.fee_run u e a (tone z w)

lemma toneAdd (u : ℝ) (a : A X)
    (z z' : X → ℂ) (w : Q → ℂ) :
    m.fee u a (tone (z + z') w) ≤ m.fee u a (tone z w) + m.fee u a (tone z' w) :=
  le_trans (le_of_eq (congrArg _ (by ext; simp [tone, add_mul]))) (h.add_le ..)

lemma distance (u : ℝ) (a : A X) (p p' : X → Q → ℂ) :
    dist (m.fee u a p) (m.fee u a p') ≤ m.fee u a (p - p') := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact le_trans (le_of_eq (congrArg _ (by ext; simp))) (h.add_le ..)
  · rw [sub_le_iff_le_add, ← h.neg _ _ (p - p')]
    exact le_trans (le_of_eq (congrArg _ (by ext; simp))) (h.add_le ..)

lemma toneDistance (u : ℝ) (a : A X) (z z' : X → ℂ) (w : Q → ℂ) :
    dist (m.fee u a (tone z w)) (m.fee u a (tone z' w)) ≤
      m.fee u a (tone (z - z') w) :=
  (h.distance ..).trans (le_of_eq (congrArg _ (by ext; simp [tone, sub_mul])))

lemma cont_reread [Alphabet X] (hl : l ≤ u) (f : X → S)
    {w : Q → ℂ} (sw : EvenList w) :
    Continuous (fun z => m.fee u (reread A l u f) (tone z w)) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨D,hd⟩ := (Set.finite_range fun q => ‖w q‖).bddAbove
  obtain ⟨δ,hδ,hsmall⟩ := h.tame hl D (half_pos he)
  have close : ∀ᶠ z' in 𝓝 z, ∀ x, ‖(z' - z) x‖ ≤ δ := by
    rw [eventually_all]
    intro x
    have c : Continuous (fun z' => ‖(z' - z) x‖) := by simp; fun_prop
    exact (c.tendsto z).eventually (p := (· ≤ δ)) (ge_mem_nhds (by simpa))
  filter_upwards [close] with z' hz
  exact lt_of_le_of_lt (h.toneDistance ..)
    ((hsmall f sw (fun q => hd ⟨q,rfl⟩) hz).trans_lt (half_lt_self he))

lemma toneShift [Alphabet X] (hl : l ≤ u) {a : A X} (ha : Lower l a)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {w : Q → ℂ} (sw : EvenList w) (hw : ∀ q, ‖w q‖ ≤ d)
    {z : X → ℂ} (hz : ∀ x, ‖z x‖ ≤ e)
    (f : X → S) (pred : Refines f z) :
    m.fee u a (tone z w) ≤ 4 * (e * d) + 2 * (u-l) * √(shannon f) := by
  have hp (x q) : ‖tone z w x q‖ ≤ e * d := by
    rw [tone, norm_mul]
    exact mul_le_mul (hz x) (hw q) (norm_nonneg _) he
  conv_lhs => rw [show u = l + (u-l) by ring]
  exact (h.shift ha (mul_nonneg he hd) sw hp pred
    ⟨u-l, sub_nonneg.mpr hl⟩).2

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
