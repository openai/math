module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.DG.PostH
import OAI.NumberTheory.Langlands.Price.SeqMap

/-!
# Specification descends through a retraction respecting generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG Function

private lemma bij_iso {X Y : Type} [Category.{0} X] [Category.{0} Y]
    {F G : X ⥤ Y} (e : F ≅ G) {x y : X}
    (h : Bijective (fun a : x ⟶ y => F.map a)) :
    Bijective (fun a : x ⟶ y => G.map a) := by
  constructor
  · intro a b hab
    dsimp only at hab
    apply h.1
    rw [← cancel_mono (e.hom.app y), e.hom.naturality, e.hom.naturality, hab]
  · intro g
    obtain ⟨a,ha⟩ := h.2 (e.hom.app x ≫ g ≫ e.inv.app y)
    dsimp only at ha
    refine ⟨a, ?_⟩
    rw [← cancel_epi (e.hom.app x), ← e.hom.naturality, ha]
    simp

private lemma ret_bij {X Y Z : Type} [Category.{0} X] [Category.{0} Y] [Category.{0} Z]
    (A : X ⥤ Y) (B : Y ⥤ X) {T : X ⥤ Z} {S : Y ⥤ Z}
    (e : A ⋙ B ≅ 𝟭 _) (r : B ⋙ T ≅ S) {x y : X}
    (h : Bijective (fun a : A.obj x ⟶ A.obj y => S.map a)) :
    Bijective (fun a : x ⟶ y => T.map a) := by
  have bt : Bijective ((fun b => T.map b) ∘ (fun a : A.obj x ⟶ A.obj y => B.map a)) :=
    bij_iso r.symm h
  have ab : Bijective ((fun b => B.map b) ∘ (fun a : x ⟶ y => A.map a)) :=
    bij_iso e.symm bijective_id
  have b : Bijective (fun a : A.obj x ⟶ A.obj y => B.map a) :=
    ⟨Injective.of_comp bt.1, Surjective.of_comp ab.2⟩
  exact bij_iso (Functor.isoWhiskerRight e T ≪≫ T.leftUnitor)
    (bt.comp ((b.of_comp_iff' _).mp ab))

private lemma pre_iso {K : Shape} {D E T : DGCat.{0}} {F : Enh D E}
    {x : Diag K D} {y : Diag K E} (e : F.comp x ≅ y) :
    Nonempty ((F.pre T).h ⋙ (x.pre T).h ≅ (y.pre T).h) := by
  rw [← Strict.comp_h, ← DGCat.Obj.comp_pre]
  exact ⟨NatIso.ofComponents (fun g => (g.post K).h.mapIso e) (fun a => (interchange a _).symm)⟩

variable {B : SealBase} {s t : Seal B} {m : Mode} {D E : DGCat.{0}}
  {α : Enh s.S t.S} (d : ∀ i, (s.price i).Display (t.price i) α.h)

include d

lemma Echo.pre_display {F : Enh t.S E} (h : t.Echo m F) : s.Echo m (F.comp α) where
  up allow i x hx mx := by
    rw [DGCat.Obj.comp_assoc]
    apply h.up allow i (α.comp x) (Price.SeqSummit.comp hx (d i).mapBounded)
    simpa only [← (d i).mass] using! mx
  down allow i x hx mx := by
    rw [DGCat.Obj.comp_assoc]
    apply h.down allow i (α.comp x) (Price.TwrSummit.comp hx (d i).mapBounded)
    simpa only [← (d i).mass] using! mx

lemma Orth.pre_display {F G : Enh t.S E} (h : t.Orth F G) : s.Orth (F.comp α) (G.comp α) :=
  fun i _ _ _ a b => h i ((d i).high_iff.mpr a) ((d i).low_iff.mpr b)

lemma Ready.pre_display {p : Enh D E} {F : Enh t.S E} (h : t.Ready m p F) :
    s.Ready m p (F.comp α) where
  conservative := h.conservative
  echo := h.echo.pre_display d
  cuts i _ _ _ _ _ _ tri a b y e := by
    obtain ⟨x,u,c,hc⟩ := h.cuts i _ _ (α.exact tri) ((d i).high_iff.mpr a)
      ((d i).low_iff.mpr b) y e
    exact ⟨x,u,c,by rw [DGCat.Obj.comp_h_map]; exact hc⟩
  up allow i x hx := by
    rw [DGCat.Obj.comp_assoc]
    exact h.up allow i (α.comp x) (Price.SeqSummit.comp hx (d i).mapBounded)
  down allow i x hx := by
    rw [DGCat.Obj.comp_assoc]
    exact h.down allow i (α.comp x) (Price.TwrSummit.comp hx (d i).mapBounded)

omit d

/-- The basic part of Spec, before lift and uniqueness. -/
structure Starts {B : SealBase} (s : Seal B) (m : Mode) : Prop where
  agreement : Nonempty (s.test.comp s.gen ≅ B.eval)
  conservative : s.test.h.ReflectsIsomorphisms
  display (i : B.I) : (s.price i).Display (B.price i) s.test.h
  complete (i : B.I) : m.Complete (s.price i)

include d in
theorem Spec.transfer (hs : s.Spec m) (ht : t.Starts m)
    {β : Enh t.S s.S} (r : α.comp β ≅ t.S.eta) (g : β.comp t.gen ≅ s.gen) :
    t.Spec m where
  agreement := ht.agreement
  conservative := ht.conservative
  display := ht.display
  complete := ht.complete
  lift {D E} _ _ {p F k} ready given := by
    have ext : Nonempty (α.comp s.gen ≅ t.gen) := by
      refine ⟨(α.post _).h.mapIso g.symm ≪≫ ?_⟩
      change α.comp (β.comp t.gen) ≅ _
      rw [← DGCat.Obj.comp_assoc]
      exact (t.gen.pre _).h.mapIso r ≪≫ eqToIso (DGCat.Obj.eta_comp _)
    have giv : Nonempty (p.comp k ≅ (F.comp α).comp s.gen) := by
      rw [DGCat.Obj.comp_assoc F]
      exact ⟨given.some ≪≫ (F.post _).h.mapIso ext.some.symm⟩
    obtain ⟨G,⟨e⟩,⟨k'⟩⟩ := hs.lift (ready.pre_display d) giv
    refine ⟨G.comp β,?_,?_⟩
    · rw [← DGCat.Obj.comp_assoc]
      exact ⟨(β.pre _).h.mapIso e ≪≫ eqToIso (DGCat.Obj.comp_assoc ..) ≪≫
        (F.post _).h.mapIso r ≪≫ eqToIso (DGCat.Obj.comp_eta _)⟩
    · rw [DGCat.Obj.comp_assoc]
      exact ⟨(G.post _).h.mapIso g ≪≫ k'⟩
  bijective {D} _ {F G} a b o := by
    have u := pre_iso (T := D) r
    rw [DGCat.Obj.eta_pre, Strict.id_h] at u
    exact ret_bij (α.pre D).h (β.pre D).h u.some (pre_iso g).some
      (hs.bijective (a.pre_display d) (b.pre_display d) (o.pre_display d))

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
