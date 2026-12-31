module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner.Weave
import OAI.NumberTheory.Langlands.GradeScore
import OAI.NumberTheory.Langlands.Layout.Align
import OAI.NumberTheory.Langlands.Score.Crossing
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.SplitBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Split grading with costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner

open Real
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C}

section

variable {I J : Type} {b δ : ℝ} {H : Layout X I} {x : Flag X}

theorem stable_send {S : Split X I} {T : Split Y I} {R : RelA X Y}
    (h : R.Blockwise S T) (g : S.StableScore x) : T.StableScore (send b R x) := by
  intro t
  rw [send, RelA.ge_pushScore]
  split
  · exact T.stable_top
  split
  · exact h.stable_push (g _)
  exact T.stable_bot

/-- Any split cost dominates each grouping.
And the cost is robust to alignment. -/
theorem cost_map (hb : 0 ≤ b) (f : I → J) :
    cost b (H.map f) x ≤ cost b H x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, h⟩ := get hb H x hε
  exact Matches.bound (L := H.map f) (x:=x) (b:=b) (u := u) ⟨h.1, fun t s => h.2 t (f ⁻¹' s), h.3⟩

theorem cost_align (hb : 0 ≤ b) (hd : 0 ≤ δ) {L : Layout X I}
    (r : H.Aligns (len C) L (δ^2)) : cost b L x ≤ cost b H x + 4*b*δ := by
  obtain ⟨R, g, -, h, -⟩ := r
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, a, s, m⟩ := get hb H x hε
  apply Matches.bound (u := send b R u)
  refine ⟨send_band hb _ _, stable_send g s, ?_⟩
  rw [send_seq]

  exact (dist_triangle ..).trans
    ((add_le_add ((dist_comm ..).le.trans (send_change hb hd h u)) m).trans (le_of_eq (by ring)))

theorem cost_refines (hb : 0 ≤ b) (hd : 0 ≤ δ) {L : Layout X J} {f : I → J}
    (r : H.Refines (len C) L f (δ^2)) : cost b L x ≤ cost b H x + 4*b*δ :=
  (cost_align hb hd r).trans (add_le_add (cost_map hb _) le_rfl)

variable [Fintype I] [LinearOrder I]

private def turn (S : Split X I) (x : Flag X) : Flag X :=
  S.grading.rankMono.mapScore2 x

private theorem turn_band (S : Split X I) (hx : Band b x) : Band b (turn S x) :=
  S.grading.inRange_mapScore2 hx

private theorem turn_dist (S : Split X I) (x y : Flag X) :
    dist (turn S x) (turn S y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [← one_mul (dist x y ^ 2)]
  refine Score.d2_sq_le_of_gap zero_le_one x.l2 y.l2 (turn S x).l2 (turn S y).l2 ?_ ?_
  all_goals
    intros
    exact S.grading.rankMono.gap_le ..

/-- Grade along a layout. -/
private def fold (b : ℝ) (H : Layout X I) (x : Flag X) : Flag X :=
  send b H.pack (turn H.split (send b H.pack.flip x))

private theorem fold_dist (b) (H : Layout X I) (x y) :
    dist (fold b H x) (fold b H y) ≤ dist x y :=
  (send_dist ..).trans ((turn_dist ..).trans (send_dist ..))

private theorem fold_band (hb : 0 ≤ b) (H : Layout X I) (x) :
    Band b (fold b H x) := send_band hb _ _

private theorem fold_through (h : Fine b δ H.pack) {u} (hu : Band b u)
    (x : Flag X) :
    dist (fold b H x) (send b H.pack (turn H.split u)) ≤
      dist (send b H.pack u) x + 4*b*δ := by
  refine (send_dist ..).trans ((turn_dist ..).trans ((dist_triangle ..).trans
    (add_le_add ((send_dist ..).trans (dist_comm ..).le) (h.back hu))))

private theorem fold_fix (h : Fine b δ H.pack) (x) :
    dist (fold b H x) x ≤ 2*cost b H x + 4*b*δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, a, s, m⟩ := get h.1 H x (half_pos hε)
  have w := fold_through h a x
  rw [turn, s.grade] at w
  exact (dist_triangle ..).trans ((add_le_add (w.trans (add_le_add m le_rfl)) m).trans
    (le_of_eq (by ring)))

private theorem fold_align (h : Fine b δ H.pack) {L : Layout X I}
    (r : L.Aligns (len C) H (δ^2)) (u : Flag L.obj) (x : Flag X) :
    dist (send b L.pack (turn L.split u)) (fold b H x) ≤
      dist (send b L.pack u) x + 16*b*δ := by
  obtain ⟨R, g, d, r, -⟩ := r
  have agree v : dist (send b L.pack v) (send b H.pack (send b R v)) ≤ 4*b*δ := by
    rw [send_seq]
    exact send_change h.1 h.2 r _

  have w : dist (send b R (turn L.split u)) (turn H.split (send b R u)) ≤ 4*b*δ := by
    rw [dist_comm]
    have z := L.split.grading.dist_sq_pushScore H.split.grading R u h.1
    rw [g.grade] at z
    exact four h.1 h.2 z d
  refine (dist_triangle ..).trans ((add_le_add (agree _)
    ((dist_triangle ..).trans (add_le_add ((send_dist ..).trans w)
      ((dist_comm ..).le.trans ((fold_through h (send_band h.1 R u) x).trans
        (add_le_add ((dist_triangle ..).trans (add_le_add
          ((dist_comm ..).le.trans (agree u)) le_rfl)) le_rfl)))))).trans (le_of_eq (by ring)))

variable [Finite J]

private theorem turn_product (S : Split X (J × I))
    (hx : (S.map Prod.fst).StableScore x) :
    S.StableScore (turn (S.map Prod.snd) x) := by
  let Q := S.map Prod.snd
  let W := S.map Prod.fst
  have hw : Q.grading.Blockwise W W := by
    apply Split.grading_blockwise
    intro s t
    change S.proj (Prod.snd ⁻¹' t) ≫ₐ S.proj (Prod.fst ⁻¹' s) =
      S.proj (Prod.fst ⁻¹' s) ≫ₐ S.proj (Prod.snd ⁻¹' t)
    rw [Split.proj_seq, Split.proj_seq, Set.inter_comm]
  intro t
  let A := (turn Q x).ge t
  have w : W.Stable A := hw.stableScore hx t
  have q : Q.Stable A := Q.grading.stableScore x t
  change S.Stable A
  rw [Split.stable_iff]

  rintro ⟨a, j⟩ v hv
  rw [show ({(a, j)} : Set (J × I)) = (Prod.fst ⁻¹' {a}) ∩ (Prod.snd ⁻¹' {j}) by
    ext ⟨_, _⟩; simp, ← Split.proj_proj]
  exact w {a} (q {j} hv)

/-- Up to defect costs, folding does not increase an opposite row's cost; the bound
here is even for the resulting cost on the common refinement. -/
private theorem cost_product (h : Fine b δ H.pack) {M : Layout X (J × I)} {L : Layout X J}
    (l : M.Refines (len C) L Prod.fst (δ^2))
    (r : M.Refines (len C) H Prod.snd (δ^2)) (x : Flag X) :
    cost b M (fold b H x) ≤ cost b L x + 20*b*δ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, a, s, m⟩ := get h.1 (M.map Prod.fst) x hε
  have hm : dist (send b M.pack u) x ≤ cost b L x + 4*b*δ + ε :=
    m.trans (add_le_add (cost_align h.1 h.2 (Layout.Aligns.symm l)) le_rfl)
  apply Matches.bound (u := turn (M.split.map Prod.snd) u)
  exact ⟨turn_band _ a, turn_product _ s, (fold_align h
    (L := M.map Prod.snd) r u x).trans ((add_le_add hm le_rfl).trans (le_of_eq (by ring)))⟩

end

/-- Export the fold estimate without fixing the high-block ordering. -/
theorem exists_row_fold {I : Type} [Fintype I] {b δ} {H : Layout X I}
    (h : Fine b δ H.pack) (c : Flag X) :
    ∃ y, Band b y ∧
      (∀ x, dist y x ≤ dist c x + (2*cost b H x + 4*b*δ)) ∧
      (∀ {J : Type} [Finite J] {M : Layout X (J × I)} {L : Layout X J},
        M.Refines (len C) L Prod.fst (δ^2) →
        M.Refines (len C) H Prod.snd (δ^2) →
        cost b M y ≤ cost b L c + 20*b*δ) := by
  let : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  exact ⟨fold b H c, fold_band h.1 H c,
    fun x => (dist_triangle ..).trans (add_le_add (fold_dist ..) (fold_fix h x)),
    fun l r => cost_product h l r c⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Corner
