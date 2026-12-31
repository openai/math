module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Piece.Edge

/-!
# Size estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

open Finset

namespace Piece
variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {A : Tokens} {z : Cell Badge} {x : Badge}
  (p : Piece S d T R A z x)

lemma width_diff (S : Scheme) (X Y : Badges) :
    S.width X - S.width Y = S.width (X \ Y) - S.width (Y \ X) := by
  have k (P Q : Badges) : S.width (P \ Q) + S.width Q = S.width (P ∪ Q) := by
    unfold Scheme.width Badges.width
    rw [←sum_union sdiff_disjoint,sdiff_union_self_eq_union]
  linarith only [k X Y,(k Y X).trans (congrArg _ (union_comm ..))]

lemma width_ge (S : Scheme) (X : Badges) : 0 ≤ S.width X :=
  sum_nonneg fun _ _ => width_nonneg ..

include p

lemma gross : (S.width z.A : ℝ) ≤ ceiling S T := by
  have e : S.width z.A - S.width (S.base d A) ≤ 1 := by
    rw [width_diff]
    exact ((sub_le_self _ (width_ge ..)).trans p.extra).trans (mesh_le_one _)
  refine le_trans ?_ (add_le_add (Scheme.base_bound (S:=S) (d:=d) p.word) (le_refl (1:ℝ)))
  exact_mod_cast sub_le_iff_le_add'.mp e

variable (small : (dials d).wob ≤ mesh d.n)
include small

lemma base_size {y : Badge} (m : y ∈ S.base d A) :
    y.width S.col ≤ 2 * mesh d.n := by
  rw [Badge.width,ite_eq_left (Scheme.base_col m)]
  obtain ⟨t,a,j⟩ := mem_biUnion.mp m
  obtain ⟨_,_,rfl⟩ := mem_image.mp j
  rw [Brush.plus_q (S.valid ..),Scheme.brush]
  have z : (dials d).z ≤ mesh d.n :=
    le_trans (le_add_of_nonneg_left (dials d).beta_pos.le) small
  simp only
  split
  · rw [Dials.step,p.lit _ a,ite_eq_right (by decide)]
    have h := (dials d).enlarged_hi
    change _ ≤ mesh d.n + _ + _ at h
    unfold Dials.wob at small; linarith
  · rw [ite_eq_left (p.lit _ a)]
    linarith [mesh_pos d.n]
  · rw [ite_eq_left (p.lit _ a)]
    change (dials d).z / 4 ≤ _
    linarith [mesh_pos d.n]

lemma size {y : Badge} (m : y ∈ z.A) :
    y.width S.col ≤ 2 * mesh d.n := by
  by_cases s : y ∈ S.base d A
  · exact p.base_size small s
  have u : y.width S.col ≤ mesh d.n :=
    le_trans (single_le_sum (f := fun x => x.width S.col) (fun _ _ => width_nonneg ..)
      (mem_sdiff.mpr ⟨m,s⟩)) p.extra
  linarith [mesh_pos d.n]

lemma shortfall : S.width (S.base d A \ z.A) ≤ 2 * mesh d.n :=
  calc
    _ ≤ ∑ _y ∈ S.base d A \ z.A, 2 * mesh d.n :=
      sum_le_sum fun _ k => p.base_size small (mem_sdiff.mp k).1
    _ ≤ _ := by
      rw [sum_const]
      conv_rhs => rw [←one_nsmul (2 * mesh d.n)]
      exact nsmul_le_nsmul_left (mul_nonneg (by norm_num) (mesh_pos _).le) p.lost

lemma near (l : S.Legible d T) (r : T.kit.tokens.card * (dials d).wob ≤ mesh d.n) :
    |(S.width z.A - S.debit z.G) - A.width S.col| ≤ 2 * mesh d.n := by
  have m : S.net d A - A.width S.col ≤ mesh d.n :=
    (l.net_lit p.word p.lit).trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card p.word)) (dials d).wob_pos.le).trans r)
  have n := l.net_nonneg p.word
  unfold Scheme.net at m n
  rw [p.grains]
  have e := width_diff S z.A (S.base d A)
  rw [abs_le]
  constructor
  · linarith only [p.shortfall small, width_ge S (z.A \ S.base d A),e,n]
  · linarith only [p.extra, width_ge S (S.base d A \ z.A),e,m]

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
