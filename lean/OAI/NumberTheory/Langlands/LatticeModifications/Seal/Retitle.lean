module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import Mathlib.CategoryTheory.Equivalence

/-!
# Retitling a seal

Transport across a shape isomorphism. The priced tester is also allowed
to change, so long as the new one has a compatible display out of the
seal and prices are not lost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG

variable {B : SealBase} (s : Seal B)

/-- Change shape, price naming and test, keeping the same sealed category. -/
abbrev retitle (A : SealBase) (e : A.K.Hom B.K)
    (price : A.I → Price s.S.triCat) (test : Enh s.S A.T) : Seal A where
  S := s.S
  gen := (e.pull _).obj s.gen
  price := price
  test := test

variable {s} {A : SealBase} {e : A.K.Hom B.K} {m : Mode}
  {price : A.I → Price s.S.triCat} {test : Enh s.S A.T}
  (cover : ∀ i, ∃ j, s.price i = price j)
  {D E : DGCat.{0}}

include cover

theorem Echo.of_retitled {F : Enh s.S D}
    (h : (s.retitle A e price test).Echo m F) : s.Echo m F where
  up allow i x := by
    obtain ⟨j, t⟩ := cover i
    rw [t]
    exact h.up allow j x
  down allow i x := by
    obtain ⟨j, t⟩ := cover i
    rw [t]
    exact h.down allow j x

theorem Orth.of_retitled {F G : Enh s.S D}
    (h : (s.retitle A e price test).Orth F G) : s.Orth F G := by
  intro i
  obtain ⟨j, t⟩ := cover i
  rw [t]
  exact h j

theorem Ready.of_retitled {p : Enh D E} {F : Enh s.S E}
    (h : (s.retitle A e price test).Ready m p F) : s.Ready m p F where
  conservative := h.conservative
  echo := h.echo.of_retitled cover
  cuts i := by
    obtain ⟨j, t⟩ := cover i
    rw [t]
    exact h.cuts j
  up allow i := by
    obtain ⟨j, t⟩ := cover i
    rw [t]
    exact h.up allow j
  down allow i := by
    obtain ⟨j, t⟩ := cover i
    rw [t]
    exact h.down allow j

omit cover

private theorem undo {K L : Shape} {p : K.Hom L} {q : L.Hom K}
    (h : p.comp q = .id _) (X : Diag L D) :
    (q.pull D).obj ((p.pull D).obj X) = X := by
  rw [← Strict.comp_obj, ← Shape.Hom.comp_pull, h, Shape.Hom.id_pull]
  rfl

private theorem cancels {K L : Shape} {p : K.Hom L} {q : L.Hom K}
    (h : p.comp q = .id _) (D : DGCat.{0}) :
    (p.pull D).h ⋙ (q.pull D).h = 𝟭 _ := by
  rw [← Strict.comp_h, ← Shape.Hom.comp_pull, h, Shape.Hom.id_pull, Strict.id_h]

private theorem invert {K L : Shape} {p : K.Hom L} {q : L.Hom K}
    (h : q.comp p = .id _) (h' : p.comp q = .id _)
    (X Y : Diag L D) :
    Function.Bijective ((p.pull D).h.map (X := X) (Y := Y)) :=
  (CategoryTheory.Equivalence.mk _ _ (eqToIso (cancels h' D).symm)
    (eqToIso (cancels h D))).fullyFaithfulFunctor.map_bijective X Y

theorem restrict_retitle :
    (s.retitle A e price test).restrict D = s.restrict D ⋙ (e.pull D).h := by
  change (((e.pull _).obj s.gen).pre D).h = _
  rw [DGCat.Obj.pull_pre, Strict.comp_h]

/-- The same category seals the new presentation. -/
theorem Spec.retitle (h : s.Spec m)
    (inv : ∃ g : B.K.Hom A.K, g.comp e = .id _ ∧ e.comp g = .id _)
    (cover : ∀ i, ∃ j, s.price i = price j)
    (agree : Nonempty (test.comp ((e.pull _).obj s.gen) ≅ A.eval))
    (cons : test.h.ReflectsIsomorphisms)
    (display : ∀ i, (price i).Display (A.price i) test.h)
    (complete : ∀ i, m.Complete (price i)) :
    (s.retitle A e price test).Spec m where
  agreement := agree
  conservative := cons
  display := display
  complete := complete
  bijective a b o := by
    obtain ⟨g, hl, hr⟩ := inv
    rw [restrict_retitle]
    exact (invert hl hr _ _).comp (h.bijective
      (a.of_retitled cover) (b.of_retitled cover) (o.of_retitled cover))

  lift := by
    intro D E _ _ p F k ready given
    obtain ⟨g, hl, hr⟩ := inv
    have t : Nonempty ((g.pull E).obj (p.comp k) ≅
        (g.pull E).obj (F.comp ((e.pull _).obj s.gen))) :=
      given.map (g.pull E).h.mapIso
    rw [DGCat.Obj.pull_comp, DGCat.Obj.pull_comp, undo hr] at t
    obtain ⟨G, iso, gen⟩ := h.lift (ready.of_retitled cover) t
    have t' : Nonempty ((e.pull D).obj (G.comp s.gen) ≅
        (e.pull D).obj ((g.pull D).obj k)) :=
      gen.map (e.pull D).h.mapIso
    rw [DGCat.Obj.pull_comp, undo hl] at t'
    exact ⟨G, iso, t'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
