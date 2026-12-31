module

public import OAI.NumberTheory.Langlands.PNT.Basic

/-! Intervals with either endpoint convention or coincident endpoints. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Set

/-- An interval from `a` to `b`, with either convention at each endpoint. -/
structure Window (a b : ℝ) (s : Set ℝ) : Prop where
  le : a ≤ b
  lower : Ioo a b ⊆ s
  upper : s ⊆ Icc a b

namespace Window
variable {a b : ℝ} {s : Set ℝ}

lemma Icc (h : a ≤ b) : Window a b (Set.Icc a b) := ⟨h, Ioo_subset_Icc_self, .rfl⟩
lemma Ioo (h : a ≤ b) : Window a b (Set.Ioo a b) := ⟨h, .rfl, Ioo_subset_Icc_self⟩
lemma Ioc (h : a ≤ b) : Window a b (Set.Ioc a b) :=
  ⟨h, Ioo_subset_Ioc_self, Ioc_subset_Icc_self⟩
lemma Ico (h : a ≤ b) : Window a b (Set.Ico a b) :=
  ⟨h, Ioo_subset_Ico_self, Ico_subset_Icc_self⟩

lemma bddAbove (h : Window a b s) : BddAbove s :=
  bddAbove_Icc.mono h.upper

/-- Translation by `t`. -/
lemma translate (h : Window a b s) (t : ℝ) :
    Window (t+a) (t+b) {x | x-t ∈ s} := by
  refine ⟨by gcongr; exact h.le, ?_, ?_⟩
  · rintro x ⟨hx, hx'⟩
    exact h.lower ⟨by linarith, by linarith⟩
  · intro x hx
    obtain ⟨hx, hx'⟩ := h.upper hx
    exact ⟨by linarith, by linarith⟩

end Window

/-- Either `Iio b` or `Iic b`. -/
structure Cut (b : ℝ) (I : Set ℝ) : Prop where
  lower : Iio b ⊆ I
  upper : I ⊆ Iic b

lemma Cut.closed (b : ℝ) : Cut b (Iic b) := ⟨Iio_subset_Iic_self, .rfl⟩

lemma Cut.bddAbove {b : ℝ} {I : Set ℝ} (h : Cut b I) : BddAbove I :=
  bddAbove_Iic.mono h.upper

lemma Window.exists_cuts {a b : ℝ} {s : Set ℝ} (h : Window a b s) :
    ∃ I J : Set ℝ, Cut a I ∧ Cut b J ∧ I ⊆ J ∧ s = J \ I := by
  refine ⟨Iic a \ s, Iic a ∪ s, ⟨?_, sdiff_subset⟩, ⟨?_, ?_⟩,
    sdiff_subset.trans subset_union_left, ?_⟩
  · intro x (hx : x < a)
    exact ⟨hx.le, fun hm => hx.not_ge (h.upper hm).1⟩
  · intro x (hx : x < b)
    rcases le_or_gt x a with hx'|hx'
    · exact Or.inl hx'
    · exact Or.inr (h.lower ⟨hx', hx⟩)
  · rintro x (hx|hx)
    · exact (show x ≤ a from hx).trans h.le
    · exact (h.upper hx).2
  · ext
    simp only [mem_sdiff, mem_union]
    tauto

namespace Size
variable {ι E : Type} [AddCommGroup E] (S : Size ι) {I J : Set ℝ}

lemma sum_window_sdiff (h : I ⊆ J) (hJ : BddAbove J) (f : ι → E) :
    ∑ i ∈ S.window (J \ I), f i =
      ∑ i ∈ S.window J, f i - ∑ i ∈ S.window I, f i := by
  classical
  have hI := hJ.mono h
  have he : S.window (J \ I) = S.window J \ S.window I := by
    ext
    rw [S.mem_window (hJ.mono sdiff_subset), Finset.mem_sdiff, S.mem_window hI, S.mem_window hJ,
      mem_sdiff]
  rw [he]
  exact Finset.sum_sdiff_eq_sub fun _ hx =>
    (S.mem_window hJ).mpr (h ((S.mem_window hI).mp hx))

variable [SMul ℝ E] (w : ι → E)

lemma total_sdiff (h : I ⊆ J) (hJ : BddAbove J) :
    S.total w (J \ I) = S.total w J - S.total w I :=
  S.sum_window_sdiff h hJ _

lemma mass_sdiff (h : I ⊆ J) (hJ : BddAbove J) :
    S.mass w (J \ I) = S.mass w J - S.mass w I :=
  S.sum_window_sdiff h hJ _

end Size

end OAI.NumberTheory.Langlands.PNT
