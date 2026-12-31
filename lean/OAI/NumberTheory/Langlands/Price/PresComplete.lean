module

public import OAI.NumberTheory.Langlands.Price.PresStall
public import OAI.NumberTheory.Langlands.Price.SeqMap

/-!
# Direct completeness of the script localization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

open seq

section

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

lemma lift_chain (c : HasCospans F) (s : F.EssSurj)
    (X : ℕ → D) (f : ∀ i, X i ⟶ X (i+1)) :
    ∃ (Y : ℕ → C) (d : ∀ i, Y i ⟶ Y (i+1)) (a : ∀ i, X i ≅ F.obj (Y i)),
      ∀ i, f i ≫ (a (i+1)).hom = (a i).hom ≫ F.map (d i) := by
  let B i := Σ Y, X i ≅ F.obj Y
  have b i : Nonempty (B i) := by
    obtain ⟨Y,⟨e⟩⟩ := s.mem_essImage (X i)
    exact ⟨⟨Y,e.symm⟩⟩
  have step (i) (u : B i) : ∃ v : B (i+1), ∃ g, f i ≫ v.2.hom = u.2.hom ≫ F.map g := by
    obtain ⟨v⟩ := b (i+1)
    obtain ⟨Z,t,g,h,e⟩ := c (u.2.inv ≫ f i ≫ v.2.hom)
    refine ⟨⟨Z,v.2 ≪≫ asIso (F.map t)⟩,g,?_⟩
    rw [← e,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
    rfl
  choose v g h using step
  let u i : B i := Nat.rec (b 0).some v i
  exact ⟨fun i => (u i).1,fun i => g i (u i),fun i => (u i).2,fun i => h i (u i)⟩

end

variable {A D L : DGCat.{0}}

lemma post_lift {F : Enh A L} (c : HasCospans F.h) (s : F.h.EssSurj)
    (X : Diag seq L) : ∃ Y, Nonempty (X ≅ F.comp Y) := by
  obtain ⟨Y,d,a,h⟩ := lift_chain _ c s X.ob X.step
  obtain ⟨e,_⟩ := full_iso X (F.comp (seq.mk Y d)) a
    (fun i => by rw [DGCat.Obj.comp_step,mk_step]; exact h i)
  exact ⟨_,⟨e⟩⟩

lemma reflect_post {G : Enh L D} [G.h.ReflectsIsomorphisms] {X Y : Diag seq L}
    (f : X ⟶ Y) (h : IsIso ((G.post seq).h.map f)) : IsIso f := by
  apply isIso_of_atV
  intro i
  have a : IsIso (atV ((G.post seq).h.map f) i) :=
    (vert D i).h.map_isIso ((G.post seq).h.map f)
  rw [atV_post_enh] at a
  exact isIso_of_reflects_iso _ G.h


section

variable {G : Enh L D} {X Y Z : Diag seq L}

lemma send_pre_iso {u : Y ⟶ Z} (h : Send G u) (e : X ≅ Y) :
    Send G (e.hom ≫ u) := by
  let i := (G.post seq).h.mapIso e
  refine IsColim.square h i.symm (Iso.refl _) ?_
  rw [Iso.refl_hom, Category.comp_id, Functor.map_comp]
  exact (i.inv_hom_id_assoc _).symm

lemma send_diagonal [G.h.ReflectsIsomorphisms] {F : Enh A L} {B C W : Diag seq A}
    (p : B ⟶ W) (q : B ⟶ C)
    (hp : IsIso (((G.comp F).post seq).h.map p)) (hq : Send (G.comp F) q) :
    ∃ Z, ∃ u : F.comp W ⟶ Z, Send G u := by
  rw [DGCat.Obj.comp_post, DGCat.Obj.comp_h] at hp
  have : IsIso ((F.post seq).h.map p) := reflect_post (G := G) _ hp
  exact ⟨_,_,send_pre_iso ((send_comp G F q).mp hq) (asIso ((F.post seq).h.map p)).symm⟩

end

variable [Stable D] [Stable L] {P : Price D.triCat} {Q : Price L.triCat}

lemma complete_diagonal {F : Enh A L} {G : Enh L D}
    (c : HasCospans F.h) (s : F.h.EssSurj) (d : Q.Display P G.h)
    (dc : P.DirectComplete)
    (lift : ∀ W : Diag seq A, P.StrongSeq ((G.comp F).comp W) →
      ∃ Z, ∃ u : F.comp W ⟶ Z, Send G u) : Q.DirectComplete := by
  apply directComplete_iff_seq.mpr
  intro X x
  obtain ⟨W,⟨e⟩⟩ := post_lift c s X
  have y : P.SeqSummit (G.comp X) := x.comp d.mapBounded
  obtain ⟨_,_,a⟩ := dc.seqConv y
  have w : P.StrongSeq ((G.comp F).comp W) := by
    rw [DGCat.Obj.comp_assoc]
    exact (stable_strongSeq dc).via_iso ((G.post seq).h.mapIso e) a.src.strong
  obtain ⟨_,u,h⟩ := lift W w
  have : Q.SRC (e.hom ≫ u) :=
    d.src_comp.mp ((a.src.strong.src_iff dc).mpr (send_pre_iso h e))
  exact ⟨_,_,this.seqConv x.bounded⟩

/-- Direct completeness of the script localization.

Here F is quotient-like: it has cospans and is essentially surjective;
G is the price display. Their composite is the apex functor on scripts.
-/
theorem complete_pres {R : DGCat.{0}} [Stable R] {S : Diag seq R → Prop} {j : Enh R D}
    (a : ScriptCone S j) (e : S = P.Pres j)
    {F : Enh (Scripts S) L} {G : Enh L D} (sq : G.comp F = a.apex)
    (c : HasCospans F.h) (s : F.h.EssSurj) (d : Q.Display P G.h)
    (dc : P.DirectComplete) : Q.DirectComplete := by
  subst S
  apply complete_diagonal c s d dc
  have := d.reflectsIsomorphisms
  rw [sq]
  intro W w
  obtain ⟨_,_,p,q,x,_,y⟩ := script_diagonal dc a W w
  exact send_diagonal p q (by rw [sq]; exact x) (by rw [sq]; exact y)

end OAI.NumberTheory.Langlands.Price
