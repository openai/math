module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportUtil
import OAI.NumberTheory.Langlands.TriCat.Glue

/-!
# Gluing a finite list of additive readings
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory Limits

namespace SupportLaw

variable {D : TriCat.{0}} {G : Type*} [AddCommGroup G]

theorem zero_of_addOn {P : D → Prop} {Q : D → G}
    (a : D.AddOn P Q) {X} (hx : P X) (z : IsZero X) : Q X = 0 := by
  obtain ⟨Y, f, g, _, _, t, _, _⟩ := D.split X X
  have := D.iso₁' t z
  have e : D.ext X X X := ⟨0, 0, D.of_iso' (Iso.refl X) (asIso f).symm (Iso.refl X) t
    (z.eq_of_src ..) (z.eq_of_tgt ..)⟩
  simpa using a hx hx hx e

variable {E : Type} [AddCommMonoid E] {S : E → D → Prop}
variable {ι : Type*} (h : SupportLaw D S)
include h

theorem induction (r : List E) (l : List ι) (v : ι → E)
    (cover : Joint S r ≤ S (l.map v).sum)
    (P : D → Prop)
    (single : ∀ i ∈ l, ∀ X, Joint S (v i :: r) X → P X)
    (base : ∀ X, Joint S r X → IsZero X → P X)
    (ext : ∀ X Y Z, Joint S r X → Joint S r Y → Joint S r Z →
      P X → P Z → D.ext X Y Z → P Y) :
    ∀ X, Joint S r X → P X := by
  induction l generalizing r with
  | nil => exact fun X hx => base X hx (h.zero (by simpa using cover X hx))
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons] at cover
    apply (h.glue_of_le cover).induction P (single i List.mem_cons_self) _ ext
    refine ih _ (fun _ hx => hx.1) ?_ (fun X hx => base X hx.2)
      (fun X Y Z x y z => ext X Y Z x.2 y.2 z.2)
    exact fun j hj X x => single j (List.mem_cons_of_mem _ hj) X ⟨x.1, x.2.2⟩

theorem unique (r : List E) (l : List ι) (v : ι → E)
    (cover : Joint S r ≤ S (l.map v).sum)
    {Q R : D → G}
    (a : D.AddOn (Joint S r) Q)
    (b : D.AddOn (Joint S r) R)
    (single : ∀ i ∈ l, ∀ X, Joint S (v i :: r) X → Q X = R X) :
    ∀ X, Joint S r X → Q X = R X := by
  refine h.induction r l v cover _ single ?_ ?_
  · intro X x z
    rw [zero_of_addOn a x z, zero_of_addOn b x z]
  · intro X Y Z x y z px pz t
    rw [a x y z t, b x y z t, px, pz]

theorem glue_list (r : List E) (l : List ι) (v : ι → E)
    (cover : Joint S r ≤ S (l.map v).sum)
    (Q : ι → D → G)
    (a : ∀ i ∈ l, D.AddOn (Joint S (v i :: r)) (Q i))
    (agree : ∀ i ∈ l, ∀ j ∈ l, ∀ X, Joint S (v i :: v j :: r) X → Q i X = Q j X) :
    ∃ R : D → G, D.AddOn (Joint S r) R ∧
      ∀ i ∈ l, ∀ X, Joint S (v i :: r) X → R X = Q i X := by
  induction l generalizing r with
  | nil => exact ⟨fun _ => 0, fun _ _ _ _ _ _ _ => (zero_add _).symm, by simp⟩
  | cons i l ih =>
    let t := (l.map v).sum :: r
    have hi : i ∈ i :: l := List.mem_cons_self
    have sub : l ⊆ i :: l := fun _ => List.mem_cons_of_mem i
    obtain ⟨B, b, bq⟩ := ih t (fun _ x => x.1)
      (fun j hj => (a j (sub hj)).mono fun _ x => ⟨x.1, x.2.2⟩)
      (fun j hj k hk X x => agree j (sub hj) k (sub hk) X ⟨x.1, x.2.1, x.2.2.2⟩)
    have cross : ∀ X, Joint S (v i :: t) X → Q i X = B X := by
      refine h.unique (v i :: t) l v (fun _ x => x.2.1)
        ((a i hi).mono fun _ x => ⟨x.1, x.2.2⟩)
        (b.mono fun _ x => x.2) ?_
      intro j hj X x
      rw [bq j hj X ⟨x.1, x.2.2⟩]
      exact agree i hi j (sub hj) X ⟨x.2.1, x.1, x.2.2.2⟩
    rw [List.map_cons, List.sum_cons] at cover
    obtain ⟨R, add, left, right⟩ := TriCat.Glue.extend (h.glue_of_le cover) (a i hi) b
      (fun X x y => cross X ⟨x.1, y⟩)
    refine ⟨R, add, ?_⟩
    intro j hj X x
    rcases List.mem_cons.mp hj with rfl | hj
    · exact left X x
    · have xt : Joint S t X :=
        ⟨h.mono (Dom.of_mem (List.mem_map_of_mem hj)) X x.1, x.2⟩
      exact (right X xt).trans (bq j hj X ⟨x.1, xt⟩)

end SupportLaw
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
