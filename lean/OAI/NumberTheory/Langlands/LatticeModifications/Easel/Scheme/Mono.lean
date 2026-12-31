module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch

/-!
# Monochromatic badge words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

/-- Nonempty monochromatic word. -/
def Stroke (S : Scheme) (X : Badges) := X.Nonempty ∧ ∀ x ∈ X, x.col = S.col

lemma face_slots (S : Scheme) : S.face.slots = {S.col.1} := by simp [face,Face.slots]

namespace Stroke
variable {X : Badges} (h : S.Stroke X)
include h

lemma width_eq : Vacuum.width X = ray S.face (X.width S.col) := by
  funext c
  by_cases e : c = S.col
  · simp [Vacuum.width,ray,e,face]
  have : X.width c = 0 :=
    sum_eq_zero fun _ m => ite_eq_right (fun r => e (r.symm.trans (h.2 _ m)))
  simp [Vacuum.width,ray,this,face,e]

lemma pos : (0 : ℝ) < X.width S.col :=
  Rat.cast_pos.mpr (sum_pos (fun x k => by rw [Badge.width,ite_eq_left (h.2 x k)]; exact x.pos) h.1)

lemma face : X.face ⊆ S.face :=
  image_subset_iff.mpr fun _ m => mem_singleton.mpr (h.2 _ m)

lemma slots : X.slots = {S.col.1} := by
  have k {x} (m : x ∈ X) : x.slot = S.col.1 := congrArg Prod.fst (h.2 _ m)
  obtain ⟨_,a⟩ := h.1
  exact Subset.antisymm (image_subset_iff.mpr fun _ m => mem_singleton.mpr (k m))
    (singleton_subset_iff.mpr (mem_image.mpr ⟨_,a,k a⟩))

lemma unary (s : X ⊆ T.badges) : (T.shelf S.face).Unary S.col.1 X :=
  ⟨s,show S.col.1 ∈ S.face.slots by simp [S.face_slots],h.slots⟩

lemma multi (s : X ⊆ T.badges) : (T.shelf S.face).Multi X :=
  ⟨s,singleton_nonempty _,h.face,h.slots.trans S.face_slots.symm⟩

lemma fat {δ : ℝ} (e : δ ≤ X.width S.col) : Fat δ X := by
  intro s b
  rw [h.slots,mem_singleton] at b
  exact ⟨S.col.2,by rw [b]; exact e⟩

lemma up {R : ℝ} (e : (X.width S.col : ℝ) ≤ R) : UpTo R X := by
  intro c
  rw [h.width_eq,ray]
  split
  · exact e
  · exact h.pos.le.trans e

lemma balanced : Balanced X :=
  ⟨_,h.pos,h.up le_rfl,h.fat (half_le_self h.pos.le)⟩

end Stroke

lemma stroke (S : Scheme) (d : Draft) (a : A.Nonempty) : S.Stroke (S.base d A) := by
  obtain ⟨t,k⟩ := a
  obtain ⟨_,y⟩ := (S.brush (dials d) t).paid_ne
  exact ⟨⟨_,mem_biUnion.mpr ⟨_,k,y⟩⟩,fun _ m => base_col m⟩

lemma test_nonempty {R} (a : TestWord S.face T.kit R A m) : A.Nonempty := by
  refine Nonempty.mono a.marked.subset ?_
  rw [word_one a.slots]
  exact singleton_nonempty _

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
