module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Split

import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Periodic profiles

A wing witnesses the profile of the kernel of a differential, along
with its complementary image, via a triangle. Two complementary wings
give periodic triangles. Thus we can read off profiles even when the
periodic images are obtained another way.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory Oriel
open scoped Ac

private theorem short {D : Ac.{0}} [Abel D] {V : D}
    {A B C : Sb V} {τ : Mor V V}
    (p : τ.push A = B) (q : C = A ⊓ τ.ker) :
    ∃ i : Mor C.obj A.obj, ∃ g : Mor A.obj B.obj,
      ShortExactA i g ∧ i ≫ₐ A.incl = C.incl ∧ g ≫ₐ B.incl = A.incl ≫ₐ τ := by
  have le : C ≤ A := q ▸ inf_le_left
  suffices (A.incl ≫ₐ τ).range = B by
    subst this
    refine ⟨_,_, ⟨Sb.ofLE_monic le, ExactA.iff_range.mpr ?_, Mor.factor_epic _⟩,
      Sb.ofLE_incl le, Mor.factor_incl _⟩
    apply A.incl_monic.push_injective
    rw [←Mor.range_seq, Sb.ofLE_incl, Sb.range_incl, Mor.ker_factor,
      Mor.ker_seq, Mor.push_pull, Sb.range_incl, inf_comm]
    exact q
  rw [Mor.range_seq, Sb.range_incl, p]

variable {H : Heart} {m : Mint H} {r : ℝ} {V : H.C}
  {W X Y Z : m.metal.C.Obj}
  {e : W ≅ m.up.obj V} {A B C : Sb V}
  {f : X ⟶ W}
  {z v : W ⟶ W}

/-- Triangle through f with kernel C and image B via z. -/
def Wing (e : W ≅ m.up.obj V) (B C : Sb V) (f : X ⟶ W) (z : W ⟶ W) :=
  Green m.metal f ∧ ∃ i : m.up.obj C.obj ⟶ X, ∃ p : X ⟶ m.up.obj B.obj,
    m.metal.C.triCat.tri i p ∧ (i ≫ f) ≫ e.hom = m.up.map C.incl ∧
    p ≫ m.up.map B.incl = f ≫ z ≫ e.hom

theorem Profile.wing (pf : Profile e A f) (h : m.Good r) {τ : Mor V V}
    (k : z ≫ e.hom = e.hom ≫ m.up.map τ)
    (p : τ.push A = B) (q : C = A ⊓ τ.ker) :
    Wing e B C f z := by
  refine ⟨pf.green h, ?_⟩
  obtain ⟨j,r⟩ := pf
  obtain ⟨i,g,t,hi,hg⟩ := short p q
  have a : m.up.map i ≫ m.up.map A.incl = m.up.map C.incl :=
    (m.up.map_comp ..).symm.trans (congrArg m.up.map hi)
  have b : m.up.map g ≫ m.up.map B.incl = m.up.map A.incl ≫ m.up.map τ :=
    (m.up.map_comp ..).symm.trans ((congrArg m.up.map hg).trans (m.up.map_comp ..))
  refine ⟨m.up.map i ≫ j.inv, j.hom ≫ m.up.map g,
    (triangle_up h t).of_iso (.refl _) j.symm (.refl _), ?_, ?_⟩
  · rw [Category.assoc, r, Category.assoc, Iso.inv_hom_id_assoc, a]
  · rw [Category.assoc, b, k, ←Category.assoc f, r, Category.assoc]

namespace Wing

variable (w : Wing e B C f z) (w' : Wing e C B f v)
include w w'

private theorem rotate :
    ∃ Y Z, ∃ i : Y ⟶ X, ∃ p : X ⟶ Z, ∃ j : Z ⟶ X, ∃ q : X ⟶ Y,
      m.metal.C.triCat.tri i p ∧ m.metal.C.triCat.tri j q ∧
      (q ≫ i) ≫ f = f ≫ z ∧ (p ≫ j) ≫ f = f ≫ v ∧ Profile e B (i ≫ f) := by
  obtain ⟨_,j,q,u,hj,hq⟩ := w
  obtain ⟨_,i,p,t,hi,hp⟩ := w'
  refine ⟨_,_,_,_,_,_,t,u,?_,?_,?_⟩
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc q, Category.assoc q, hi, hq, Category.assoc]
  · apply (cancel_mono e.hom).mp
    rw [Category.assoc p, Category.assoc p, hj, hp, Category.assoc]
  · rw [Profile, hi]

theorem leads : Leads (f ≫ z) f :=
  let ⟨_,_,_,_,_,_,_,_,h,_⟩ := rotate w w'
  ⟨_, h.symm⟩

theorem split {d d' : X ⟶ X} (k : d ≫ f = f ≫ z) (k' : d' ≫ f = f ≫ v) :
    Split m.metal.C.triCat d' d :=
  let ⟨_,_,_,_,_,_,t,u,h,h',_⟩ := rotate w w'
  ⟨_,_,_,_,_,_,t,u, w.1.inlet.ext w.1.1.1 (h'.trans k'.symm),
    w.1.inlet.ext w.1.1.1 (h.trans k.symm)⟩

theorem profile {i : Y ⟶ X} {p : X ⟶ Z} {j : Z ⟶ X} {q : X ⟶ Y}
    (t : m.metal.C.triCat.tri i p) (u : m.metal.C.triCat.tri j q)
    (k : (q ≫ i) ≫ f = f ≫ z) :
    Profile e B (i ≫ f) := by
  obtain ⟨_,_,_,_,_,_,t',u',h,_,r⟩ := rotate w w'
  have same := period_same _ t u t' u' w.1.1 w.1.1
    (w.1.inlet.ext w.1.1.1 (k.trans h.symm))
  exact r.change (same.post f)

end Wing
end OAI.NumberTheory.Langlands.LatticeModifications.Stern
