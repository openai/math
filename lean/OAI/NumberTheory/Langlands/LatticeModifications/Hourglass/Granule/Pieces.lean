module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Brace
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Frame

/-!
# Geometry for the one-cell rank test

Each of the compared cells is close to an actual word. In the wide cell the
entire belt is added, yet the added width is just one mesh. In a beaded cell
only a single badge is replaced. We know the fastest paid badge exactly, since
the belt is in the speed gap immediately below the badge removed.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply Vacuum Dust Easel Finset

variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {b : Belt} {β χ : Badge}
  {A M : Tokens}

lemma stroke_part {X Y : Badges} (s : S.Stroke Y) (inc : X ⊆ Y) (ne : X.Nonempty) :
    S.Stroke X :=
  ⟨ne, fun x m => s.2 x (inc m)⟩

private lemma left_fits {X Y Z : Cell Badge} (f : Z.Fits T.badges) (j : Join X Y Z) :
    X.Fits T.badges :=
  ⟨j.base.left.trans f.sub, j.dust.left.trans f.grains,
    fun m => (f.apart (j.dust.left m)).mono_left j.base.left⟩

private lemma lost_none {X Y : Badges} (inc : X ⊆ Y) : (X \ Y).card ≤ 1 := by
  rw [sdiff_eq_empty_iff_subset.mpr inc, card_empty]
  exact Nat.zero_le _

lemma slower_trans {x y z} (a : T.slower x y) (l : T.slower y z) : T.slower x z :=
  Tray.lags_iff.mpr ((Tray.lags_iff.mp a).trans (Tray.lags_iff.mp l))

private lemma extra {X Y : Badges} (p : Slack S d T b β) (inc : Y ⊆ X ∪ b.all) :
    S.width (Y \ X) ≤ mesh d.n := by
  have sub : Y \ X ⊆ b.all := by
    intro x m
    obtain ⟨u, v⟩ := mem_sdiff.mp m
    exact (mem_union.mp (inc u)).resolve_left v
  calc
    _ ≤ S.width b.all :=
      sum_le_sum_of_subset_of_nonneg sub fun x _ _ => ite_nonneg x.pos.le le_rfl
    _ = mesh d.n := by
      rw [Scheme.width, Badges.width, Belt.all, sum_image p.inj.injOn]
      simp only [Badge.width, p.col, p.width, ↓reduceIte, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (pos p)).ne'

variable (h : Case S d T R b β χ A M)
include h

lemma belt_lag (j : Fin b.n) : T.slower (b.bead j) χ := by
  have a := h.belt.below j
  rcases eq_or_ne β χ with rfl | ne
  · exact a
  · exact slower_trans a
      (h.combined.wins _ ((S.base_cat d (word_cat h)).left h.original.mem) ne)

private lemma width_eq : Tokens.width (A ∪ M) = A.width := by
  rw [Tokens.width_union h.disj, h.nil, add_zero]

lemma widthR_eq : Tokens.widthR (A ∪ M) = A.widthR := by
  funext c
  unfold Tokens.widthR
  rw [width_eq h]

lemma orig_sub : A ⊆ T.kit.tokens := (word_cat h).left.trans h.word

variable (l : S.Legible d T)
include l

lemma start_piece : Piece S d T R (A ∪ M) (start S d A M) χ where
  word := h.word
  lit := h.literal
  lower := by rw [width_eq h]; exact h.lower
  upper := by rw [widthR_eq h]; exact h.upper
  fit := l.fits h.word
  stroke := ⟨⟨_, h.combined.mem⟩, fun _ m => Scheme.base_col m⟩
  first := h.combined
  grains := rfl
  lost := lost_none Finset.Subset.rfl
  extra := extra h.belt subset_union_left

lemma wide_piece : Piece S d T R (A ∪ M) (wide S d b A M) χ := by
  have a := start_piece h l
  have m : χ ∈ (wide S d b A M).A := subset_union_left a.first.mem
  refine { a with
    fit := (frame h l).fits
    stroke := ⟨⟨_, m⟩, ?_⟩
    first := ⟨m, ?_⟩
    grains := rfl
    lost := lost_none subset_union_left
    extra := extra h.belt Finset.Subset.rfl }
  · refine forall_mem_union.mpr ⟨a.stroke.2, ?_⟩
    intro x mem
    obtain ⟨j, -, rfl⟩ := mem_image.mp mem
    exact h.belt.col j
  · refine forall_mem_union.mpr ⟨a.first.wins, ?_⟩
    intro x mem _
    obtain ⟨j, -, rfl⟩ := mem_image.mp mem
    exact belt_lag h j

lemma beaded_piece (j : Fin b.n) : Piece S d T R A (beaded S d b β A j) (b.bead j) := by
  have c := wide_piece h l
  have k := (frame h l).right j
  refine {
    word := orig_sub h
    lit := fun _ m => h.literal _ (subset_union_left m)
    lower := h.lower
    upper := h.upper
    fit := left_fits c.fit k
    stroke := stroke_part c.stroke k.base.left ⟨_, mem_insert_self _ _⟩
    first := ⟨mem_insert_self _ _, ?_⟩
    grains := rfl
    lost := ?_
    extra := extra h.belt (insert_subset (subset_union_right (bead_all j))
      ((erase_subset ..).trans subset_union_left)) }
  · intro x mem ne
    obtain ⟨neβ, m⟩ := mem_erase.mp ((mem_insert.mp mem).resolve_left ne)
    exact h.belt.above j x (base_actual (orig_sub h) m) (h.original.wins x m neβ)
  · apply le_trans (b := ({β} : Badges).card) _ (card_singleton _).le
    apply card_le_card
    intro x m
    obtain ⟨u, v⟩ := mem_sdiff.mp m
    exact mem_singleton.mpr (by
      by_contra ne
      exact v (mem_insert_of_mem (mem_erase.mpr ⟨ne, u⟩)))

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
