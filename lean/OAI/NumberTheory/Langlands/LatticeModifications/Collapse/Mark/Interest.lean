module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Interleaving a vertical direction with the identity

We want the two compositions to be the payor's *actual scalar*,
not merely some transformation whose shift part is
pointwise isomorphic to the identity. Also want a single
comparison both ways, natural in the reading object.

The key is paying twice the interest. From just one-sided factorization
of an actual scalar through a self-consistent move, we get a two-sided
interleaving with the *square* of that actual scalar. No coherence choices.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

open CategoryTheory Limits DG

-- Overlaps involving identity functors on objects
set_option backward.isDefEq.respectTransparency false

@[expose] public section

variable {C : DGCat.{0}}

variable (m : Mark C) (t : 𝟭 C.Obj ⟶ 𝟭 C.Obj)

/-- One-sided factoring of a scalar through the move.
Think of borrowing the direction now and later returning by a move
in a complementary direction. -/
def Advance : Prop :=
  ∀ X : C.Obj, ∃ b : m.obj X ⟶ X, m.arrow X ≫ b = t.app X

/-- At doubled cost (square scalar), the return is itself usable
as a forward move. And calculated from *any* one-sided advance. -/
structure Interest (back : m.h ⟶ 𝟭 C.Obj) : Prop where
  out (X) : m.arrow X ≫ back.app X = t.app X ≫ t.app X
  in_ (X) : back.app X ≫ m.arrow X = t.app (m.obj X) ≫ t.app (m.obj X)
  any (X) (b : m.obj X ⟶ X) : m.arrow X ≫ b = t.app X → back.app X = b ≫ t.app X

end

section

variable {C : DGCat.{0}} [Stable C]
variable {m : Mark C} {t : 𝟭 C.Obj ⟶ 𝟭 C.Obj}

omit [Stable C] in
@[reassoc] private lemma slide (t : 𝟭 C.Obj ⟶ 𝟭 C.Obj) {X Y : C.Obj} (f : X ⟶ Y) :
    f ≫ t.app Y = t.app X ≫ f :=
  t.naturality f

public theorem Advance.other (l : m.Advance t) (s : m.Self) (X : C.Obj) :
    ∃ a : m.obj X ⟶ X, a ≫ m.arrow X = t.app (m.obj X) := by
  obtain ⟨Z, g, p⟩ := C.triCat.cone (m.arrow X)
  apply p.lift
  obtain ⟨b, e⟩ := l Z
  rw [← slide, ← e, m.naturality_assoc, s,
    ← Category.assoc, ← m.h.map_comp, p.comp, m.h.map_zero, zero_comp]

public theorem Advance.interest (l : m.Advance t) (s : m.Self) :
    ∃ back, m.Interest t back := by
  choose a d using l.other s
  choose b e using l
  let r (X) : m.obj X ⟶ X := b X ≫ t.app X
  have z (X) (c : m.obj X ⟶ X) (h : m.arrow X ≫ c = t.app X) :
      c ≫ t.app X = a X ≫ t.app X := by
    rw [slide, ← d, Category.assoc, h]
  have u (X) : r X = a X ≫ t.app X := z X _ (e X)
  have nat (X Y) (f : X ⟶ Y) :
      m.h.map f ≫ r Y = r X ≫ f := by
    rw [u X]; dsimp [r]
    rw [slide t (b Y), slide_assoc, ← d,
      Category.assoc, ← m.naturality_assoc, e, Category.assoc, slide]
  let back : m.h ⟶ 𝟭 C.Obj := ⟨r, nat⟩
  refine ⟨back, ?_, ?_, ?_⟩
  · intro X
    change m.arrow X ≫ b X ≫ _ = _
    rw [← Category.assoc, e]
  · intro X
    change r X ≫ _ = _
    rw [u, Category.assoc, ← slide, ← Category.assoc, d]
  · exact fun X c h => (u X).trans (z X c h).symm

end

section

variable {C : DGCat.{0}} {E : Type} [AddCommMonoid E] {M : E → Mark C}

/-- The scalar transformation from relaxing then unshifting. -/
@[expose] public noncomputable def scalar (m : Mark C) (w : m.T ≅ C.eta) :
    𝟭 C.Obj ⟶ 𝟭 C.Obj where
  app X := m.arrow X ≫ atV w.hom X
  naturality X Y f := by
    change f ≫ m.arrow Y ≫ atV w.hom Y = ((m.arrow X ≫ atV w.hom X : X ⟶ X) ≫ f)
    rw [m.naturality_assoc, Category.assoc]
    congr 1
    have t := (natH w.hom).naturality f
    rw [C.eta_h_map] at t
    exact t

private lemma repay_step (h : Law M) {d e q}
    (sum : d + e = q) (w : (M q).T ≅ C.eta) (X) :
    ∃ i : (M e).obj ((M d).obj X) ≅ X,
      (M d).arrow X ≫ (M e).arrow _ ≫ i.hom =
        ((M q).scalar w).app X := by
  subst q
  obtain ⟨i, g⟩ := h.add d e X
  refine ⟨i.symm ≪≫ (isoH w).app X, ?_⟩
  change _ ≫ _ ≫ i.inv ≫ _ = _
  rw [← Category.assoc, ← g, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

public theorem Law.advance (h : Law M) {d e q} (sum : d + e = q) (w : (M q).T ≅ C.eta) :
    (M d).Advance ((M q).scalar w) := by
  intro X
  obtain ⟨_, g⟩ := repay_step h sum w X
  exact ⟨_, g⟩

/-- The return arrow is also an effective move on the object:
charging e + q (i.e. twice the cost minus d). -/
public theorem Interest.effective (h : Law M) {d e q}
    (sum : d + e = q) (w : (M q).T ≅ C.eta) {back}
    (g : (M d).Interest ((M q).scalar w) back) (X) :
    ∃ i : (M (e + q)).obj ((M d).obj X) ≅ X,
      back.app X = (M (e + q)).arrow _ ≫ i.hom := by
  obtain ⟨i, k⟩ := repay_step h sum w X
  obtain ⟨j, f⟩ := h.add e q ((M d).obj X)
  refine ⟨j ≪≫ (isoH w).app _ ≪≫ i, ?_⟩
  rw [g.any X _ k, Category.assoc, slide _ i.hom]
  change _ ≫ ((M q).arrow _ ≫ _) ≫ _ = _ ≫ j.hom ≫ _
  rw [Category.assoc, ← Category.assoc _ j.hom, f, Category.assoc]
  rfl

public theorem Law.interest [Stable C] (h : Law M) {d e q}
    (sum : d + e = q) (w : (M q).T ≅ C.eta) :
    ∃ back, (M d).Interest ((M q).scalar w) back :=
  (h.advance sum w).interest (h.self d)

end

section

variable {C : DGCat.{0}} [Stable C]
variable {m : Mark C} {t : 𝟭 C.Obj ⟶ 𝟭 C.Obj}

/-- Even factoring *after evaluation* is enough to see the return. -/
public theorem Advance.observe
    (l : m.Advance t) (s : m.Self) {back : m.h ⟶ 𝟭 C.Obj} (i : m.Interest t back)
    {D : Type} [Category D] (F : C.Obj ⥤ D) (X)
    (b : F.obj (m.obj X) ⟶ F.obj X)
    (h : F.map (m.arrow X) ≫ b = F.map (t.app X)) :
    F.map (back.app X) = F.map (t.app (m.obj X)) ≫ b := by
  obtain ⟨c, hc⟩ := l X
  rw [i.any _ _ hc, slide]
  obtain ⟨a, f⟩ := l.other s X
  rw [← f, Category.assoc, hc, F.map_comp, F.map_comp, Category.assoc, h]

end

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
