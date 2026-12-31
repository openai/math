module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Dress.Tailor
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Glow

/-!
# Dress from three stacks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

open Point Finset _root_.Filter

variable {I : Type} {U : UFrame I}
variable {A : Badges} {z : I → Badge → ℕ}
variable {f : Face}

lemma Nest.tailor (n : Nest U A z) (h : Hot U A z) (sub : A.face ⊆ f) :
    Dress.Tailor U z A f (fun D => Nest U D.hull z ∧ Hot U D.hull z) := by
  obtain ⟨a,g⟩ := n.glow h
  have hi : ∀ᶠ W : ℚ in atTop, ∀ c ∈ f, A.width c < W :=
    (Filter.eventually_all_finset f).mpr fun _ _ => eventually_gt_atTop _
  filter_upwards [hi, eventually_gt_atTop 0] with W lo pos
  intro m hm
  obtain ⟨P,w,d,G,l⟩ := g.stack (q := fun _ => W) (f := f) (fun _ _ => pos)
  have room (c) (hc : c ∈ f) : (A ∪ P).width c < m * W := by
    rw [arm_width w d hc]
    calc
      _ < W + W := add_lt_add_left (lo c hc) _
      _ = 2 * W := (two_mul _).symm
      _ ≤ m * W := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) pos.le
  obtain ⟨K,s,face,width,k⟩ := G.land (arm_face w sub).subset (fun _ => m * W) room
  obtain ⟨Q,q,dq,G',l'⟩ := k.stack (q := fun _ => W) (f := f) (fun _ _ => pos)
  have col : a.col ∈ f := sub (mem_image_of_mem _ g.fast.1)
  rw [← w.face] at col
  obtain ⟨wide,hw,-⟩ := mem_image.mp col
  have sk : A ⊆ K := subset_union_left.trans s
  let D : Dress :=
    { keep := K
      price := Q
      f := f
      W := W
      n := m
      positive := pos
      armory := q
      face := face
      width := width
      disjoint := dq
      a := a
      wide := wide
      a_keep := k.fast.1
      wide_keep := s (mem_union_right _ hw)
      wide_width := w.rate _ hw }
  refine ⟨D, ?_, rfl,rfl,rfl,G'.nest,G'.hot⟩
  exact
    { sub := sk
      anchor := g.fast.1
      fast := G'.fast
      flight := (G'.nest.onFace (arm_face q face.subset).subset).flight
      wide := n.lane (l _ hw)
      workers := fun i b hb => n.lane (l' b hb) i }

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
