module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule.Pieces

/-!
# Single and bank geometry

All factors have nonempty, monochromatic paid part and hence automatically
balanced paid widths in the sense of the shelf tests. For the single
insertion, the belt lags behind the left input. For the bank, each *left*
input now lags behind its right input: it no longer has its original fastest
badge, but instead a private fastest bead. The paid widths on the left do
not vary in this bank.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule

open Supply Vacuum Dust Easel Finset

variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {b : Belt} {β χ : Badge}
  {A M : Tokens}

private lemma multi {z : Cell Badge} {x} (p : Piece S d T R A z x) :
    (T.shelf S.face).Multi z.A :=
  p.stroke.multi p.fit.sub

private lemma lags {X Y} (u : S.Stroke X) (v : S.Stroke Y) {y} (m : y ∈ Y)
    (k : ∀ x ∈ X, T.slower x y) : (T.shelf S.face).Lags X Y :=
  fun _ e => ⟨_, m, congrArg Prod.fst ((u.2 _ e).trans (v.2 _ m).symm), k _ e⟩

variable (h : Case S d T R b β χ A M)
include h

private lemma missing (i : Fin b.n) : b.bead i ∉ (S.base d A).erase β :=
  fun m => h.belt.fresh i (base_actual (orig_sub h) (erase_subset _ _ m))

private lemma beaded_width (i j : Fin b.n) :
    Badges.width (beaded S d b β A i).A = Badges.width (beaded S d b β A j).A := by
  funext c
  simp only [Badges.width, beaded, sum_insert (missing h i), sum_insert (missing h j),
    Badge.width, h.belt.col, h.belt.width]

variable (l : S.Legible d T)
include l

private lemma single : Link S T (start S d A M).A (push b).A := by
  have p := start_piece h l
  have w := wide_piece h l
  have sub := (frame h l).left.base.right
  have s := stroke_part w.stroke sub ⟨_, bead_all ⟨0, pos h.belt⟩⟩
  refine ⟨multi p, s.multi (sub.trans w.fit.sub), ?_, s.balanced⟩
  refine lags s p.stroke p.first.mem ?_
  intro x m
  obtain ⟨j, -, rfl⟩ := mem_image.mp m
  exact belt_lag h j

private lemma pull_stroke (i : Fin b.n) : S.Stroke (pull S d b β M i).A :=
  stroke_part (wide_piece h l).stroke ((frame h l).right i).base.right ⟨_, mem_insert_self _ _⟩

private lemma bank : (T.shelf S.face).Bank (wide S d b A M).A
    (fun i => (beaded S d b β A i).A) (fun i => (pull S d b β M i).A) where
  total := multi (wide_piece h l)
  left i := multi (beaded_piece h l i)
  right i :=
    (pull_stroke h l i).multi (((frame h l).right i).base.right.trans (frame h l).fits.sub)
  cat i := ((frame h l).right i).base
  lags i := by
    have p := beaded_piece h l i
    refine lags p.stroke (pull_stroke h l i) (mem_insert_self _ _) ?_
    intro x m
    rcases eq_or_ne x (b.bead i) with rfl | ne
    · exact h.belt.below i
    · exact slower_trans (p.first.wins x m ne) (h.belt.below i)
  privateMax := by
    intro s m i
    change s ∈ S.face.slots at m
    rw [S.face_slots, mem_singleton] at m
    subst s
    have k := (beaded_piece h l i).first
    refine ⟨_, ⟨k.mem, congrArg Prod.fst (h.belt.col i), fun x e _ => k.wins x e⟩, ?_⟩
    intro j ne e
    exact ne (h.belt.inj ((mem_insert.mp e).resolve_right (missing h i)))
  same := beaded_width h

lemma fit : Fit S d T R b β χ A M where
  width := widthR_eq h
  start_piece := start_piece h l
  wide_piece := wide_piece h l
  beaded_piece := beaded_piece h l
  single := single h l
  bank := bank h l
  balanced i := (pull_stroke h l i).balanced
  lag := belt_lag h

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Granule
