module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Reel

/-!
# On costs in the representation-valued reel

Loan to the corner against a moved mark. Signal annihilation against a
larger move. And a criterion for the corner transition to preserve
other marks as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

open _root_.CategoryTheory DG

private lemma slash {C : Type} [SmallCategory C] {x y z y' z' : C}
    {f : x ⟶ y} {g : x ⟶ z} {f' : x ⟶ y'} {g' : x ⟶ z'}
    (p : Aligned f f') (q : Aligned g g')
    (i : z' ⟶ y') [IsIso i] (e : g' ≫ i = f') :
    ∃ j : y ≅ z, f ≫ j.hom = g := by
  cases p; cases q
  exact ⟨(asIso i).symm, by change _ ≫ inv i = _; rw [← e]; simp⟩

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {V U : DGCat.{0}} (E : DGCat.{0})

set_option backward.isDefEq.lazyProjDelta false

theorem floats {F : Enh V U} {m : Mark V} {n : Mark U}
    {i : F.comp m.T ≅ n.T.comp F} (e : m.before F ≫ i.hom = n.on F) :
    (n.left E).Backs (m.left E) (F.pre E).enh.h := by
  intro X
  have p : Aligned ((F.pre E).enh.h.map ((n.left E).arrow X)) (postMap X (n.on F)) :=
    (Aligned.of_eq (Strict.enh_h_map ..)).trans <|
      (preMap_aligned ..).symm.trans <|
        ((n.left_full X).pre _).trans <|
          (preMap_postMap ..).trans ((n.on_aligned _).post X).symm
  have q : Aligned ((m.left E).arrow (X.comp F)) (postMap X (m.before F)) :=
    (m.left_full _).trans ((postMap_postMap ..).trans ((m.before_aligned F).post X).symm)
  exact slash p q (postMap X i.hom) (by rw [← postMap_comp,e])

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

end

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open _root_.CategoryTheory DG LatticeModifications Cube Collapse

variable {ι κ γ : Type} {V : Test ι} {U : Test κ} {T : Test γ}

variable (E : DGCat.{0}) [Test.PushLaw] (m : V.Push)

set_option backward.isDefEq.lazyProjDelta false

omit [Test.PushLaw] in
private lemma prefix_adj {C : Type} [SmallCategory C]
    {x y z : C} (h : y = x) (f : y ⟶ z) :
    eqToHom h.symm ≫ f = Aligned.adjust f h rfl := by
  subst x
  exact Category.id_comp _

lemma mark_left (X) : (m.mark E).arrow X = (m.core.left E).arrow X := by
  rw [m.arrow_mark,m.core.left_arrow]
  exact prefix_adj _ _

variable [MoritaLaw]

lemma Clew.backs {F : Enh V.T U.T} {f}
    (a : Clew F f) (z : Still U) (n : U.Push)
    (i : m.move.f ⋙ f ≅ f ⋙ n.move.f)
    (h : ∀ x, f.map (m.s.app x) ≫ i.hom.app x = n.s.app (f.obj x)) :
    (n.mark E).Backs (m.mark E) (F.pre E).enh.h := by
  obtain ⟨j,s⟩ := a.swap z m n i h
  intro X
  rw [mark_left,mark_left]
  exact Mark.floats E s X

namespace Jump

variable {G : Gradient V.T} {d : ℚ} {n : ℕ} [Stable E]
    (j : Jump U.T G d n)

abbrev knot := (j.reel E).ob (Die.weight n)
abbrev dock := ((j.corner ⊥).pre E).enh

lemma advance (v : G.Before m.core d) (X) :
    (m.mark E).Loan ((j.knot E).ob X) ((j.dock E).ob X) := by
  rw [knot,j.reel_ob]
  obtain ⟨f,Z,k,t⟩ := j.budget v X
  exact ⟨f,Z,k,by rw [mark_left]; exact t⟩

omit [Test.PushLaw] [Stable E] in
lemma release (v : G.Before m.core (n*d)) (X) (a) :
    ((j.knot E).ob X).h.map (m.core.arrow a) = 0 := by
  rw [knot,j.reel_ob]
  change (X.comp j.fiber).h.map _ = 0
  rw [DGCat.Obj.comp_h_map,j.fiber_zero v,X.h.map_zero]

end Jump
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
