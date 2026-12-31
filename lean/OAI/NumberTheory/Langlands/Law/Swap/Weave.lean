module

public import OAI.NumberTheory.Langlands.NFlag.Bisect
import OAI.NumberTheory.Langlands.NFlag.Slice

/-! # Balanced-head flags to proto exchange -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open NFlag Port

variable {A : Ac.{0}} [Abel A] [Measured A] {X : A} {n D : ℕ}
local notation "ν" => Length.sb (len A)

theorem defect_gather (G : NFlag n (Twin X)) (x : Bool → Mor X X)
    (h : Loss (bipro.map x) G G D) :
    defect G.gather (bipro.map (fun s => bipro.map (fun _ => x s))) ≤
      D * len A (copies Bool X) := by
  apply (Twin.defect_stack _ _).trans
  let f := bipro.map x
  let u j := G.ge (j+1)
  let v j := u j ⊔ f.push (u j)
  rw [Fin.sum_univ_eq_sum_range (fun i => defect (u i) f)]
  simp only [defect, Finset.sum_sub_distrib, sub_le_iff_le_add]
  refine sum_shift_le (fun i => ν (v i)) _ _ _ _ ?_ ?_ ?_
  · intro i
    refine (len A).sb_mono (sup_le (G.anti (by omega)) ?_)
    unfold u
    rw [add_right_comm]
    exact Mor.sends_iff_push.mp (h _)
  · exact fun _ => Length.sb_nonneg _ _
  · exact fun _ => Length.sb_le _ _

theorem len_pos_of_gap (J : Twin X) (h : 0 < gap J) : 0 < len A X := by
  rw [gap_eq J false] at h
  exact (lt_of_le_of_lt ((len A).sb_nonneg _) (sub_pos.mp h)).trans_le ((len A).sb_le _)

variable [Tensor A] [TensorMeasured A] {ι : Type} {H : Bool → A}
  {Y Z : Type} [Fintype Y] [Fintype Z]

structure Ready (op : ∀ s, ι → Mor (H s) (H s)) (c : Y → Bool)
    (p : ∀ y, Port (double H (c y)) X) (F : NFlag n (Sb (copies Y X))) (D : ℕ) : Prop where
  balance : ∀ o y, (F.head o y).Balanced (p y) (18 * D)
  shift : ∀ g, Loss (bipro.map (fun y => (p y).insert (Glyph.act op (c y) g))) F F D

variable {op : ∀ s, ι → Mor (H s) (H s)}
  {F : NFlag n (Sb (copies Y X))}

theorem Ready.along {c p} (h : Ready op c p F D) (u : Y → IsoA X X) :
    Ready op c (fun y => (p y).trans (ofIso (u y))) (F.along (bipro.iso u)) D where
  balance o y := by rw [head_along_iso]; exact (h.balance o y).along _
  shift g := (h.shift g).along _ _ (by simp [bipro.map_seq_map, insert_trans, insert_ofIso])

theorem Ready.bridge (e : Y ≃ Bool × Z) (p : ∀ s, Port (double H s) X)
    (h : Ready op (fun y => (e y).1) (fun y => p (e y).1) F D)
    {δ : ℝ} (dp : 0 < δ)
    (large : 18 * D * len A (copies Y X) < δ * gap (F.group e).gather) :
    Bridge op (fun s => ((p s).trans (rep Z X)).trans (rep (Fin n) _))
      (F.group e).gather δ := by
  rw [← (len A).iso (copies.packProd X e)] at large
  have nn := (len A).nonneg (copies Bool (copies Z X))
  have le : len A (copies Z X) ≤ len A (copies Bool (copies Z X)) := by
    rw [Length.apply_bipro (len A) (fun _ : Bool => _), Fintype.sum_bool]
    exact le_add_of_nonneg_right ((len A).nonneg _)
  have flat (tight s) :
      Flat (((p s).trans (rep Z X)).trans (rep (Fin n) _))
        ((F.group e).half tight s).roll (δ * gap (F.group e).gather) := by
    let o := LinearOrder.lift' _ (Fintype.equivFin Z).injective
    obtain ⟨q, eq⟩ := F.half_head e o tight s
    have b : ∀ z, (((F.group e).half tight s).head o z).Balanced (p s) (18 * D) := by
      intro z
      rw [eq]
      have r := h.balance q (e.symm (s,z))
      rw [e.apply_symm_apply] at r
      exact r
    apply (balanced_assemble o b).flat.mono
    exact le_trans (mul_le_mul_of_nonneg_left le (by positivity)) large.le
  constructor
  · exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) large) dp.le
  · intro s; rw [project_gather]; exact flat false s
  · intro s; rw [single_gather]; exact flat true s
  intro g
  simp only [slotMap, insert_trans, insert_rep]
  refine le_trans (defect_gather (D := D) _ _ ?_) ?_
  · apply (h.shift g).along
    rw [IsoA.symm_hom, group_diag]
    congr 2
    funext s; congr 1
    funext z; rw [e.apply_symm_apply]
  · exact le_trans (mul_le_mul_of_nonneg_right
      (show (D:ℝ) ≤ 18 * D by linarith only [Nat.cast_nonneg (α := ℝ) D]) nn) large.le

end OAI.NumberTheory.Langlands.Law.Swap
