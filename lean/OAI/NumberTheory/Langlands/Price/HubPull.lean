module

public import OAI.NumberTheory.Langlands.Price.MultiPullAPI
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.Cuts.Trunc

/-!
# Pulling price to a hub

Orthogonality follows by splitting over the source of a high-to-low
map. Cuts lift by matching their low quotients. We lift summit apexes
directly on the category of sequential diagrams, using uniqueness on
the overlap.
-/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Category Limits DG

section

variable {I : Type} {A D : Type} {B C : I → Type}
    [Category.{0} A] [Category.{0} D] [∀ i, Category.{0} (B i)] [∀ i, Category.{0} (C i)]
    {F : ∀ i, A ⥤ C i} {G : ∀ i, B i ⥤ C i}
    {p : D ⥤ A} {q : ∀ i, D ⥤ B i}
    {glue : ∀ i X, (F i).obj (p.obj X) ≅ (G i).obj ((q i).obj X)}

private lemma reach (h : IsHub F G p q glue)
    {X x} {y : ∀ i, B i} (f : p.obj X ⟶ x) (g : ∀ i, (q i).obj X ⟶ y i)
    (matchup : ∀ i, ∃ e : (F i).obj x ≅ (G i).obj (y i),
      (F i).map f ≫ e.hom = (glue i X).hom ≫ (G i).map (g i)) :
    ∃ (Y : D) (u : X ⟶ Y) (a : p.obj Y ≅ x), p.map u ≫ a.hom = f := by
  choose e w using matchup
  obtain ⟨Y,a,b,z⟩ := h.essSurj x y e
  obtain ⟨u,d,-⟩ := h.full (f ≫ a.inv) (fun i => g i ≫ (b i).inv) (fun i => by
    rw [← cancel_mono ((G i).map (b i).hom), assoc, assoc, ← z,
      ← assoc, ← Functor.map_comp, ← Functor.map_comp, assoc, assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, comp_id, comp_id, w])
  exact ⟨Y,u,a,by rw [d,assoc,Iso.inv_hom_id,comp_id]⟩

end

private lemma match_low {C : TriCat.{0}} (P : Price C) {d : ℝ}
    {a x b c y z} {l : a ⟶ x} {f : x ⟶ b} {k : c ⟶ y} {g : y ⟶ z}
    (e : x ≅ y)
    (t : C.tri l f) (u : C.tri k g)
    (ha : P.High d a) (hc : P.High d c)
    (hb : P.Low d b) (hz : P.Low d z) :
    ∃ i : b ≅ z, f ≫ i.hom = e.hom ≫ g := by
  obtain ⟨h,eh⟩ := P.desc t ha hz (e.hom ≫ g)
  obtain ⟨i,ei⟩ := P.desc u hc hb (e.inv ≫ f)
  refine ⟨⟨h,i,?_,?_⟩,eh⟩
  · exact P.desc_ext t ha (P.low_mono hb (by linarith))
      (by rw [← assoc,eh,assoc,ei,Iso.hom_inv_id_assoc,comp_id])
  · exact P.desc_ext u hc (P.low_mono hz (by linarith))
      (by rw [← assoc,ei,assoc,eh,Iso.inv_hom_id_assoc,comp_id])

section

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
    {X X' Y Y' : Diag seq D} {a : X ⟶ Y} {b : X' ⟶ Y'}

private lemma match_seq (c : P.DirectComplete) (i : X ≅ X')
    (u : P.SeqConv a) (v : P.SeqConv b) :
    ∃ j : Y ≅ Y', a ≫ j.hom = i.hom ≫ b :=
  (u.isColim c).uniq ((v.iso i.symm (.refl _) (by simp)).isColim c)

private lemma seq_iso {f : X ⟶ Y'} (u : P.SeqConv a)
    (i : Y' ≅ Y) (w : f ≫ i.hom = a) : P.SeqConv f :=
  u.iso (.refl _) i.symm (by simp [← w])

end

variable {I : Type} {A : DGCat.{0}} {B C : I → DGCat.{0}}
    [Stable A] [∀ i, Stable (B i)] [∀ i, Stable (C i)]
    {F : ∀ i, Enh A (C i)} {G : ∀ i, Enh (B i) (C i)} (H : Hub F G)
    {P : Price A.triCat} {Q : ∀ i, Price (B i).triCat} {R : ∀ i, Price (C i).triCat}
    (f : ∀ i, P.Display (R i) (F i).h)
    (g : ∀ i, (Q i).Display (R i) (G i).h)

include f g

private lemma high {X d} (x : P.High d (H.p.ob X)) (i) :
    (Q i).High d ((H.q i).ob X) :=
  (g i).high_iff.mp ((R i).high_iso ((f i).high_iff.mpr x) (H.glue i X))

private lemma low {X d} (x : P.Low d (H.p.ob X)) (i) :
    (Q i).Low d ((H.q i).ob X) :=
  (g i).low_iff.mp ((R i).low_iso ((f i).low_iff.mpr x) (H.glue i X))

private lemma restricts : P.Restricts (C := H.cat.triCat) H.p.h where
  exact := H.p.exact
  orth d X Y x y u := by
    obtain ⟨_,l,t⟩ := H.cat.triCat.fiber u
    obtain ⟨a,ha⟩ := P.lift (H.p.exact t) y x (𝟙 _)
    choose b hb using fun i =>
      (Q i).lift ((H.q i).exact t) (low H f g y i) (high H f g x i) (𝟙 _)
    obtain ⟨s,hp,hq⟩ := H.root.full a b (fun i => by
      refine (R i).lift_ext ((G i).exact ((H.q i).exact t))
        ((R i).low_mono ((g i).low_iff.mpr (low H f g y i)) (by linarith))
        ((f i).high_iff.mpr x) ?_
      erw [assoc, assoc, ← H.root.natural, ← assoc,
        ← Functor.map_comp, ← Functor.map_comp, ha, hb,
        (F i).h.map_id, (G i).h.map_id, id_comp, comp_id])
    have := H.root.iso (s ≫ l) (by rw [Functor.map_comp,hp,ha]; infer_instance)
      (fun i => by rw [Functor.map_comp,hq,hb]; infer_instance)
    rw [← cancel_epi (s ≫ l), assoc,t.comp,comp_zero,comp_zero]
  cut d X := by
    obtain ⟨Y,l,a,w⟩ := reach H.root (P.proj d (H.p.ob X)) (fun i => (Q i).proj d _) (fun i =>
      match_low (R i) _ ((F i).exact (P.cut_tri ..)) ((G i).exact ((Q i).cut_tri ..))
        ((f i).high_iff.mpr (P.upper_high ..))
        ((g i).high_iff.mpr ((Q i).upper_high ..))
        ((f i).low_iff.mpr (P.lower_low ..))
        ((g i).low_iff.mpr ((Q i).lower_low ..)))
    obtain ⟨Z,s,t⟩ := H.cat.triCat.fiber l
    have t' := (H.p.exact t).of_iso (f' := H.p.h.map s) (.refl _) (.refl _) a (by simp)
      (g' := P.proj ..) (by simpa)
    obtain ⟨i,_⟩ := (P.cut_tri ..).fiber_iso t'
    exact ⟨Z,Y,P.high_iso (P.upper_high ..) i,P.low_iso (P.lower_low ..) a.symm,t.ext⟩

-- Unfold earlier when comparing post functor objects.
set_option backward.isDefEq.lazyProjDelta false in
public theorem hubPull :
    ∃ S : Price H.cat.triCat,
      S.Display P H.p.h ∧ (∀ i, S.Display (Q i) (H.q i).h) ∧
      (P.DirectComplete → (∀ i, (Q i).DirectComplete) →
        (∀ i, (R i).DirectComplete) → S.DirectComplete) := by
  obtain ⟨S,dp⟩ : ∃ S : Price H.cat.triCat, S.Display P H.p.h :=
    ⟨_,(restricts H f g).display⟩
  have dq (i) : S.Display (Q i) (H.q i).h :=
    ⟨(H.q i).exact,
      fun X => ((g i).charge _).symm.trans ((((R i).isCharge.iso (H.glue i X)).symm.trans
        ((f i).charge _)).trans (dp.charge _)),
      fun _ _ x => high H f g (dp.high x) i, fun _ _ x => low H f g (dp.low x) i⟩
  refine ⟨S,dp,dq,fun cp cq cr => directComplete_iff_seq.mpr (fun X hx => ?_)⟩
  obtain ⟨_,a,u⟩ := cp.seqConv (hx.comp dp.mapBounded)
  choose y b v using fun i => (cq i).seqConv (hx.comp (dq i).mapBounded)
  obtain ⟨Y,s,d,w⟩ := reach (H.post seq) a b (fun i =>
    match_seq (cr i) _ (u.comp (f i).mapBounded) ((v i).comp (g i).mapBounded))
  have t := seq_iso u d w
  refine ⟨Y,s,?_,hx.bounded,t.error.congr (fun i => by rw [atV_post_enh]; exact dp.cost _)⟩
  intro i
  have := dp.reflectsIsomorphisms
  have : IsIso (H.p.h.map (Y.step i)) := by erw [← DGCat.Obj.comp_step]; exact t.isConst i
  exact isIso_of_reflects_iso _ H.p.h

end OAI.NumberTheory.Langlands.Price
