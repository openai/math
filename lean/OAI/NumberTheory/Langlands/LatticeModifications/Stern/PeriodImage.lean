module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.PerRead
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.BuoyAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Rules

/-!
# Reading the periodic triangles at a single test

Two epi-mono factorizations there: one from the triangles,
one from the test claims.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory Oriel
open scoped Ac

private theorem image_same {M : Metal} {X Y Z Y' Z' V : M.C.Obj}
    {j : Z ⟶ X} {q : X ⟶ Y} {i : Y ⟶ V}
    {j' : Z' ⟶ X} {q' : X ⟶ Y'} {i' : Y' ⟶ V}
    (u : M.C.triCat.tri j q) (z : M.ok Z) (g : Green M i)
    (u' : M.C.triCat.tri j' q') (z' : M.ok Z') (g' : Green M i')
    (e : q ≫ i = q' ≫ i') :
    Same i i' := by
  obtain ⟨_,_,t,a⟩ := g.2.2
  obtain ⟨_,_,t',a'⟩ := g'.2.2
  obtain ⟨f,h⟩ := period_fac _ u t' z a' e
  obtain ⟨f',h'⟩ := period_fac _ u' t z' a e.symm
  exact ⟨⟨f,f',
    g.inlet.ext g.1.1 (by rw [Category.assoc,h',h,Category.id_comp]),
    g'.inlet.ext g'.1.1 (by rw [Category.assoc,h,h',Category.id_comp])⟩,h.symm⟩

private theorem period_image {H : Heart} {m : Mint H} {r : ℝ} {V : H.C}
    {W X Y Z : m.metal.C.Obj} {e : W ≅ m.up.obj V}
    {A : Sb V} {f : X ⟶ W} {z : W ⟶ W} {τ : Mor V V}
    {i : Y ⟶ X} {p : X ⟶ Z} {j : Z ⟶ X} {q : X ⟶ Y}
    (h : m.Good r) (a : Profile e A f)
    (k : z ≫ e.hom = e.hom ≫ m.up.map τ)
    (t : m.metal.C.triCat.tri i p) (u : m.metal.C.triCat.tri j q)
    (l : f ≫ z = q ≫ i ≫ f) :
    Profile e (τ.push A) (i ≫ f) := by
  have g : Green m.metal (f ≫ e.hom) :=
    (green_up h A.incl_monic).transfer (.refl _) (by rwa [Iso.refl_hom, Category.comp_id])
  obtain ⟨Yok,Zok⟩ := period_range _ t.ext u.ext g.1 g.1
  have b : Green m.metal (i ≫ f ≫ e.hom) := by
    obtain ⟨_,_,v,d⟩ := g.2.2
    obtain ⟨_,_,s⟩ := m.metal.C.triCat.cone (i ≫ f ≫ e.hom)
    exact ⟨Yok,g.2.1,_,_,s, m.metal.price.high_ext (t.oct_ext v s) Zok.1 d.1,
      m.metal.price.low_ext (t.oct_ext v s) Zok.2 d.2⟩
  obtain ⟨_,_,v,_,hp⟩ := (a.wing h k rfl rfl).2
  rw [Profile, Category.assoc]
  exact image_same u Zok b v (m.lift _).2 (green_up h (Sb.incl_monic _))
    (by rw [hp, ←Category.assoc f, l, Category.assoc, Category.assoc])

-- Faster unification of composed readings.
set_option backward.isDefEq.lazyProjDelta false in
public theorem perRead_of_buoy [BuoyAPI] : PerRead := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ hb _ _ e P _ f τ z hf h k _ _ i _ _ q t u l
  change Profile e.markIso (e.claim P) (e.seen.map f) at hf
  change Profile e.markIso (e.claim (P.push τ)) (e.seen.map (i ≫ f))
  rw [((BuoyAPI.active hb _ _).rates e).push P h, Functor.map_comp]
  exact period_image (z := e.seen.map z) e.good hf k (e.exactSeen t) (e.exactSeen u)
    (by simp only [←Functor.map_comp, l])

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
