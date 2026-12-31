module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Coat

/-!
# All badge cells needed in the fastest comparison are admissible

Belt badges are disjoint even from grains. The width and shelf estimates
come later. For the shift from A to A', the increment acts on wide cells
since it acts on the actual word and we add a fixed complement (the same
belt and plain word M on both sides of the increment). It then
acts on beaded cells because these have a fixed complement *inside* the
wide cells.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply Vacuum Dust Easel Finset

section Words
variable {α : Type} [DecidableEq α]

private lemma repartition {X Y Z B W : Finset α} (u : CatWords X Y Z) (v : CatWords Z B W)
    {x y} (hx : x ∈ X) (hy : y ∈ B) :
    CatWords (insert y (X.erase x)) (insert x (Y ∪ B.erase y)) W := by
  constructor
  · refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr ⟨notMem_erase _ _, ?_⟩⟩
    · have hz := disjoint_right.mp v.disj hy
      rw [mem_insert, mem_union]
      exact not_or.mpr ⟨fun e => hz (e ▸ u.left hx), not_or.mpr
        ⟨fun hy => hz (u.right hy), notMem_erase _ _⟩⟩
    · exact (disjoint_union_right.mpr ⟨u.disj, v.disj.mono u.left (erase_subset ..)⟩).mono_left
        (erase_subset ..)
  · rw [← singleton_union, ← singleton_union]
    calc
      _ = {x} ∪ X.erase x ∪ Y ∪ ({y} ∪ B.erase y) := by ac_rfl
      _ = W := by
        rw [singleton_union, singleton_union, insert_erase hx, insert_erase hy, u.eq, v.eq]

private lemma step {X X' Z Z' Y D : Finset α} (u : CatWords X Y Z) (v : CatWords X' Y Z') :
    CatWords X D X' ↔ CatWords Z D Z' := by
  constructor
  · intro h
    apply deg_cat
    rw [← u.add, ← v.add, ← h.add, add_right_comm]
  · intro h
    apply deg_cat
    apply add_right_cancel (b := deg Y)
    rw [v.add, ← h.add, ← u.add, add_right_comm]

private lemma step_join {X X' Z Z' Y D : Cell α} (u : Join X Y Z) (v : Join X' Y Z') :
    Join X D X' ↔ Join Z D Z' :=
  ⟨fun h => ⟨(step u.base v.base).mp h.base, (step u.dust v.dust).mp h.dust⟩,
   fun h => ⟨(step u.base v.base).mpr h.base, (step u.dust v.dust).mpr h.dust⟩⟩

end Words

variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {b : Belt} {β χ : Badge}
  {A M : Tokens}

lemma base_actual (a : A ⊆ T.kit.tokens) : S.base d A ⊆ actual S d T := by
  intro x m
  obtain ⟨_, k, e⟩ := mem_biUnion.mp m
  exact mem_biUnion.mpr ⟨_, a k, Brush.paid_sub e⟩

private lemma dust_actual (a : A ⊆ T.kit.tokens) {g} (m : g ∈ S.dust d A) :
    g ⊆ actual S d T := by
  obtain ⟨_, k, e⟩ := mem_biUnion.mp m
  exact fun _ x => mem_biUnion.mpr ⟨_, a k, Brush.grains_sub e x⟩

lemma pos (p : Slack S d T b β) : 0 < b.n := by
  rw [p.count]
  exact (dials d).v.2

lemma bead_all (j : Fin b.n) : b.bead j ∈ b.all := mem_image_of_mem _ (mem_univ j)

private lemma fresh (p : Slack S d T b β) : Disjoint (actual S d T) b.all := by
  refine disjoint_right.mpr ?_
  intro x m
  obtain ⟨j, -, rfl⟩ := mem_image.mp m
  exact p.fresh j

variable (h : Case S d T R b β χ A M)
include h

lemma word_cat : CatWords A M (A ∪ M) := ⟨h.disj, rfl⟩

private lemma wide_fit (l : S.Legible d T) : (wide S d b A M).Fits T.badges := by
  have f := l.fits h.word
  exact ⟨union_subset f.sub (image_subset_iff.mpr fun j _ => h.belt.mem j), f.grains,
    fun m => disjoint_union_left.mpr
      ⟨f.apart m, (fresh h.belt).symm.mono_right (dust_actual h.word m)⟩⟩

private lemma push_join : Join (start S d A M) (push b) (wide S d b A M) :=
  ⟨⟨(fresh h.belt).mono_left (base_actual h.word), rfl⟩, ⟨disjoint_empty_right _, union_empty _⟩⟩

private lemma pull_join (j : Fin b.n) :
    Join (beaded S d b β A j) (pull S d b β M j) (wide S d b A M) := by
  refine ⟨repartition (S.base_cat d (word_cat h)) (push_join h).base
    h.original.mem (bead_all j), ?_⟩
  have g := S.dust_cat d (word_cat h)
  rw [Scheme.dust_empty_iff.mpr h.plain] at g
  exact g

lemma frame (l : S.Legible d T) : Frame S d T R b β χ A M where
  fits := wide_fit h l
  left := push_join h
  right := pull_join h
  shift {A' D} h' inc := by
    have u : Join (start S d A M) (S.cell d D) (start S d A' M) :=
      S.join d ((step (word_cat h) (word_cat h')).mp inc)
    have v := (step_join (push_join h) (push_join h')).mp u
    exact ⟨u, v, fun j => (step_join (pull_join h j) (pull_join h' j)).mpr v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
