module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack
public import OAI.NumberTheory.Langlands.MeasureDefs
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Elementary stack facts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

namespace Stack

variable {G : Type*} {P : PhaseData G} {X Y Z : Stack G} {c : ℝ}

open Classical

theorem labels_union (h : X.Split P c Y Z) : X.labels = Y.labels ∪ Z.labels := by
  ext
  rw [Finset.mem_union]
  exact ⟨fun m => h.cover m, Or.rec (fun m => h.left.labels m) (fun m => h.right.labels m)⟩

variable {a : ℝ}

theorem Valid.mass (h : X.Valid P a) :
    X.band.mass = X.card * (X.r - X.l) := by
  rw [Band.mass_fiber, tsum_eq_sum (s := X.labels)]
  · rw [card, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro g hg
    rw [show X.band.fiber g = Set.Ico X.l X.r by ext; simp [hg]]
    simp [h.lt.le]
  · intro g hg
    simp [Band.fiber, hg]

theorem Valid.card_pos (h : X.Valid P a) : 0 < X.card := by
  rw [card]
  exact_mod_cast Finset.card_pos.mpr h.labels

theorem Valid.span_le (h : X.Valid P a) : X.band.span ≤ a := by
  have s : X.band.slopes = Set.Ico X.l X.r := by
    ext
    simp [Band.slopes, show ∃ g, g ∈ X.labels from h.labels]
  simpa [Band.span, Band.left, Band.right, s, h.lt] using h.short

theorem Sub.band_le (h : X.Sub Y) : Y.band ≤ X.band := by
  rintro ⟨s, g⟩
  rw [mem_band, mem_band, h.l, h.r]
  exact And.imp_right (fun m => h.labels m)

theorem Valid.sub (h : X.Valid P a) (s : X.Sub Y) (ne : Y.labels.Nonempty) :
    Y.Valid P a :=
  ⟨by rw [s.l, s.r]; exact h.lt,
    by rw [s.l, s.r]; exact h.short,
    ne, fun _ hg _ hk => h.row (s.labels hg) (s.labels hk)⟩

theorem Split.valid_left (s : X.Split P c Y Z) (h : X.Valid P a) : Y.Valid P a :=
  h.sub s.left s.left_nonempty

theorem Split.valid_right (s : X.Split P c Y Z) (h : X.Valid P a) : Z.Valid P a :=
  h.sub s.right s.right_nonempty

theorem Split.card (s : X.Split P c Y Z) : X.card = Y.card + Z.card := by
  simp [Stack.card, labels_union s, Finset.card_union_of_disjoint s.disjoint]

theorem total_nonneg (X : Stack G) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ X.total w :=
  mul_nonneg hw (Nat.cast_nonneg _)

theorem ord_nonneg (X : Stack G) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ X.ord b :=
  div_nonneg hb (Nat.cast_nonneg _)

theorem Valid.total_ord (h : X.Valid P a) (b : ℝ) : X.total (X.ord b) = b :=
  div_mul_cancel₀ b h.card_pos.ne'

theorem Valid.ord_total (h : X.Valid P a) (w : ℝ) : X.ord (X.total w) = w :=
  mul_div_cancel_right₀ _ h.card_pos.ne'

theorem Split.total (s : X.Split P c Y Z) (w : ℝ) :
    X.total w = Y.total w + Z.total w := by
  unfold Stack.total
  rw [s.card, mul_add]

theorem Shift.symm {j} (s : X.Shift P j Y) : Y.Shift P (-j) X where
  l := by rw [s.l]; simp
  r := by rw [s.r]; simp
  row := by
    intro g hg h hh
    rw [s.row hh hg, zpow_neg]
    exact ((P.step ^ j).symm_apply_apply _).symm

theorem Sub.shift (s : X.Sub Y) (h : X.Valid P a) : X.Shift P 0 Y where
  l := by simp [s.l]
  r := by simp [s.r]
  row := by
    intro g hg k hk
    simpa using h.row (s.labels hk) hg

theorem Split.shift (s : X.Split P c Y Z) (h : X.Valid P a) : Y.Shift P 0 Z where
  l := by simp [s.left.l, s.right.l]
  r := by simp [s.left.r, s.right.r]
  row := by
    intro g hg k hk
    simpa using h.row (s.right.labels hk) (s.left.labels hg)

theorem support (X : Stack G) (w : ℝ) :
    (X.band.profile w).support ≤ Band.Ico X.l X.r :=
  (X.band.support_profile_le w).trans (fun _ h => h.1)

theorem Valid.raw (h : X.Valid P a) {w} (hw : 0 ≤ w) {g} (hg : g ∈ X.labels) (s r) :
    P.raw (X.band.profile w) s r =
      if s ∈ Set.Ico X.l X.r ∧ P.row g = r then X.total w else 0 := by
  rw [P.raw_apply, tsum_eq_sum (s := X.labels)]
  · calc
      _ = ∑ _k ∈ X.labels, if s ∈ Set.Ico X.l X.r ∧ P.row g = r then w else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases he : P.row g = r <;> simp [hk, h.row hk hg, hw, he]
      _ = _ := by
        split <;> simp [total, card, mul_comm]
  · intro k hk
    simp [hk]

end Stack
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
