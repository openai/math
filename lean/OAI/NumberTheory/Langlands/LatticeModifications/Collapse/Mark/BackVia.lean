module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.LiftMark
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.BUP.Assemble

/-!
# Carrying lifted marks through a BUP of diagrams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open DG CategoryTheory

namespace Mark

section Cancel
variable {A B C : DGCat.{0}} {m : Mark A} {n : Mark B} {p : Mark C}
  {F : A.Obj ⥤ B.Obj} {G : B.Obj ⥤ C.Obj}

private theorem cancel_image (f : m.Backs n F) (t : m.Backs p (F ⋙ G)) (X) :
    ∃ i : G.obj (n.obj (F.obj X)) ≅ p.obj (G.obj (F.obj X)),
      G.map (n.arrow (F.obj X)) ≫ i.hom = p.arrow _ := by
  obtain ⟨a,b⟩ := f X
  obtain ⟨i,j⟩ := t X
  refine ⟨(G.mapIso a).symm ≪≫ i, ?_⟩
  rw [Iso.trans_hom,Iso.symm_hom,← b,G.map_comp, Category.assoc]
  change G.map _ ≫ (G.mapIso a).hom ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  exact j

theorem Backs.cancel_ess (f : m.Backs n F) (e : F.EssSurj)
    (t : m.Backs p (F ⋙ G)) : n.Backs p G := by
  intro Y
  obtain ⟨X,⟨x⟩⟩ := e.mem_essImage Y
  obtain ⟨i,j⟩ := cancel_image f t X
  refine ⟨G.mapIso (n.h.mapIso x.symm) ≪≫ i ≪≫ p.h.mapIso (G.mapIso x), ?_⟩
  rw [Iso.trans_hom,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_hom,
    ← G.map_comp_assoc,← n.naturality, G.map_comp, Category.assoc,
    ← Category.assoc _ i.hom,j,Functor.mapIso_hom,← p.naturality,← Category.assoc]
  rw [Functor.mapIso_hom,← G.map_comp,Iso.symm_hom,Iso.inv_hom_id,G.map_id,
    Category.id_comp]

private theorem cancel_right (g : n.Backs p G) (t : m.Backs p (F ⋙ G)) (X) :
    ∃ i : G.obj (F.obj (m.obj X)) ≅ G.obj (n.obj (F.obj X)),
      G.map (F.map (m.arrow X)) ≫ i.hom = G.map (n.arrow (F.obj X)) := by
  obtain ⟨a,b⟩ := g (F.obj X)
  obtain ⟨i,j⟩ : ∃ i : G.obj (F.obj (m.obj X)) ≅ p.obj (G.obj (F.obj X)),
      G.map (F.map (m.arrow X)) ≫ i.hom = p.arrow _ := t X
  refine ⟨i ≪≫ a.symm, ?_⟩
  rw [Iso.trans_hom,Iso.symm_hom,← Category.assoc,j,← b,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

end Cancel

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C}

theorem Bridge.desc {m : Mark K.cat} {n : Mark K.pre} (f : n.Backs m K.q.h)
    (v : K.Valid) {D : DGCat.{0}} {p : Mark D} {F : K.cat ⟶ D}
    (h : n.BacksMap p (K.promote ≫ F)) : m.BacksMap p F :=
  f.cancel_ess v.verdier.essSurj (Backs.ofIso h (K.promote.hComp F ≪≫
    Functor.isoWhiskerRight (DMap.hMk _) _))

variable {S : Shape}

omit [∀ i, Stable (C i)] in
theorem back_of_looks {D : DGCat.{0}} {p : Mark D}
    {g : D ⟶ (S ⤇ K.pre)}
    {n : Mark (S ⤇ K.pre)} {m : ∀ i, Mark (S ⤇ C i)}
    (b : ∀ i, n.BacksMap (m i) ((K.small i).diag S))
    (t : ∀ i, p.BacksMap (m i) (g ≫ (K.small i).diag S)) :
    p.BacksMap n g := by
  intro X
  have comp (i : I) :
      ∃ j : (K.look i).obj (g.h.obj (p.obj X)) ≅
            (K.look i).obj (n.obj (g.h.obj X)),
        (K.look i).h.map (g.h.map (p.arrow X)) ≫ j.hom =
          (K.look i).h.map (n.arrow (g.h.obj X)) := by
    have eq : (K.small i).diag S = (K.look i).arr := DMap.diag_arr ..
    have b' := b i
    have t' := t i
    rw [eq] at b' t'
    exact cancel_right (Backs.ofIso b' (K.look i).hArr)
      (Backs.ofIso t' (g.hComp _ ≪≫ Functor.isoWhiskerLeft _ (K.look i).hArr)) X
  choose j hj using comp
  obtain ⟨l,hl⟩ := K.iso_exists j
  refine ⟨l,K.look_hom_ext (fun i => ?_)⟩
  rw [Functor.map_comp,hl,hj]

/-- A bridge on source marks is transported along a diagram map
if the target marks themselves lift through the target coefficient BUP. -/
theorem Bridge.viaD {D : I → DGCat.{0}} [∀ i, Stable (D i)] {L : BUP U D}
    {n : ∀ i, Mark (C i)} {m : Mark K.cat}
    (r : Bridge K n m) (v : K.Valid)
    {p : Mark (S ⤇ L.cat)} {q : Mark (S ⤇ L.pre)} {a : ∀ i, Mark (S ⤇ D i)}
    (small : ∀ i, q.BacksMap (a i) ((L.small i).diag S))
    (top : q.BacksMap p (L.promote.diag S))
    {f : ∀ i, C i ⟶ (S ⤇ D i)} {F : K.cat ⟶ (S ⤇ L.cat)}
    (back : ∀ i, (n i).BacksMap (a i) (f i))
    (via : K.ViaD L S id f F) :
    m.BacksMap p F := by
  obtain ⟨k,u,w⟩ := r
  obtain ⟨g,j,t⟩ := via
  refine Bridge.desc w v ?_
  rw [← t]
  refine BacksMap.trans (back_of_looks small (fun i => ?_)) top
  rw [j]
  exact BacksMap.trans ((u i).ofIso (K.eval i).hArr.symm) (back i)

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
