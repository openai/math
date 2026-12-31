module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.TreadIso

/-! # Comparing positive readings across studios -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio

open _root_.CategoryTheory DG Probe Pair.Illum
open Gear

variable {ι : Type} {L : Lab ι} {U : Studio ι} {m : Seal.Mode}
variable {Y : Mint U.heart}

abbrev seenArrow (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart)
    {p q} (f : p ⟶ q) : U.seen L m Y p ⟶ U.seen L m Y q :=
  Functor.whiskerLeft (U.sight L m Y) ((evaluation ..).map f)

@[reassoc]
theorem Sightline.seenArrow_iso (x : Sightline U L m Y) (i) {p q} (f : p ⟶ q) (a b) :
    (U.seenArrow L m Y f).app (((U.stage L).gen m).obj i) ≫ (x.iso i q b).hom =
      (x.iso i p a).hom ≫ Y.up.map (U.roll.map i f) :=
  (x.vertex i).naturality f a b

theorem isIso_seenArrow (U : Studio ι) (L : Lab ι) (m : Seal.Mode) (Y : Mint U.heart)
    {p q} (f : p ⟶ q) [IsIso (U.test.gen.map f)] : IsIso (U.seenArrow L m Y f) := by
  have (X : ((U.stage L).sec m).C.Obj) : IsIso ((U.seenArrow L m Y f).app X) := by
    change IsIso (((U.look Y L m).h.obj X).h.map (U.test.gen.map f))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

variable {T : Test ι} {G : Graph} {R : Roll G T.Packet U.heart.C}

variable [Gels] [CanvasLaw] {b c} (v : U.Valid L b) (k : (Studio.mk T U.heart G R).Valid L c)
  {g : U.seed.Map G}
  {F : ((U.stage L).sec m).C ⟶ (((Studio.mk T U.heart G R).stage L).sec m).C}
  (w : ((U.stage L).gen m).post F.h ≅ (((Studio.mk T U.heart G R).stage L).gen m).pre g)
  {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
  {P : U.test.Pencil d s} {Q : T.Pencil d s}
  (matchUp : (((Studio.mk T U.heart G R).film Q).pre g).Match (U.film P))
  {r : ℝ} (y : Y.Good r)
  (l : U.Sightline L m Y) (n : (Studio.mk T U.heart G R).Sightline L m Y)
  (hi : U.High P) (cov : s.Covers L)
  (cost : ∀ ⦃z⦄, z ∈ L.tube →
    F.Shows (((U.stage L).sec m).P.price z)
      ((((Studio.mk T U.heart G R).stage L).sec m).P.price z) 1)

include v k y hi cov cost

open CategoryTheory.Functor

omit v k y hi cov cost [CanvasLaw] [Gels] in
private theorem land {C D E : Type} [Category C] [Category D] [Category E]
    {i : E} {j : C} {A B : C ⥤ D} (a : A ≅ B) {h : E ⥤ C} (f : h.obj i ⟶ j)
    {X Y : E ⥤ D} {L N : D}
    (p : h ⋙ A ≅ X) (b : X ≅ Y) (l : Y.obj i ≅ L) (n : B.obj j ≅ N) (r : N ≅ L)
    (eq : p.hom.app i ≫ (b.app i ≪≫ l).hom =
      A.map f ≫ ((a.app j ≪≫ n) ≪≫ r).hom) :
    (isoWhiskerLeft h a.symm ≪≫ p ≪≫ b).hom.app i ≫ l.hom =
      B.map f ≫ n.hom ≫ r.hom := by
  simp only [Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, Category.assoc,
    isoWhiskerLeft_hom, whiskerLeft_app, Iso.symm_hom] at eq ⊢
  rw [eq, NatTrans.naturality_assoc]
  exact (a.app _).inv_hom_id_assoc _

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

/-- Lamplight identifies positive readings on the anchors,
even relative to the specified frame and generator iso. -/
theorem reelSquare (t : Line ℚ d) :
    ∃ i : F.h ⋙ (Studio.mk T U.heart G R).seen L m Y (Q.f.obj t) ≅ U.seen L m Y (P.f.obj t),
      ((ofMap F).seq (studio (Studio.mk T U.heart G R) L m Y (Q.f.obj t))).Gel
        (studio U L m Y (P.f.obj t)) i ∧
      ∀ j a, i.hom.app (((U.stage L).gen m).obj j) ≫ (l.iso j _ a).hom =
        ((Studio.mk T U.heart G R).seen L m Y (Q.f.obj t)).map (w.hom.app j) ≫
          (n.iso _ _ (matchUp.live a)).hom ≫ Y.up.map (matchUp.iso j t a).hom := by
  obtain ⟨e,_,gel⟩ := Gear.lampSquare v.ready y.metal w (hi.positive Y) (l.frame P)
    (((n.frame Q).fpre g).usingMatch (matchUp.post Y.up)) cov
    (v.shines m y P) ((k.shines m y Q).comp cost)
  refine ⟨isoWhiskerLeft F.h ((Studio.mk T U.heart G R).lampTrace L m Y Q t).symm ≪≫
    e.line t ≪≫ U.lampTrace L m Y P t,?_,?_⟩
  · have g :=
      ((Gels.lampTrace (U := Studio.mk T U.heart G R) L m Y Q t).symm.pre (ofMap F)).trans
        ((gel t).trans (Gels.lampTrace (U := U) L m Y P t))
    exact g
  · intro j a
    exact land (h := F.h) (i := ((U.stage L).gen m).obj j)
      ((Studio.mk T U.heart G R).lampTrace L m Y Q t) (w.hom.app j)
      (e.line t) (U.lampTrace L m Y P t)
      (l.iso j (P.f.obj t) a) (n.iso (g.obj j) (Q.f.obj t) (matchUp.live a))
      (Y.up.mapIso (matchUp.iso j t a)) (e.line_sq j t a)

omit v k y hi cov cost [CanvasLaw] [Gels] in
private theorem leave {C D E H : Type} [Category C] [Category D] [Category E]
    [Category H] (up : H ⥤ D)
    (h : E ⥤ C) (i : E) {j : C} {A B : C ⥤ D} {X Y : E ⥤ D}
    (a : A ≅ B) (b : X ≅ Y) (p : h ⋙ B ≅ Y)
    (f : h.obj i ⟶ j) {L L' N N' : H}
    (l : X.obj i ≅ up.obj L) (l' : Y.obj i ≅ up.obj L')
    (n : A.obj j ≅ up.obj N) (n' : B.obj j ≅ up.obj N')
    (e : L ⟶ L') (d : N ⟶ N') (r : N ⟶ L) (r' : N' ⟶ L')
    (sq : d ≫ r' = r ≫ e)
    (ls : b.hom.app i ≫ l'.hom = l.hom ≫ up.map e)
    (ns : a.hom.app j ≫ n'.hom = n.hom ≫ up.map d)
    (eq : p.hom.app i ≫ l'.hom = B.map f ≫ n'.hom ≫ up.map r') :
    (isoWhiskerLeft h a ≪≫ p ≪≫ b.symm).hom.app i ≫ l.hom =
      A.map f ≫ n.hom ≫ up.map r := by
  have ie : IsIso (up.map e) := by rw [← l.inv_comp_eq.mpr ls]; infer_instance
  change (a.hom.app (h.obj i) ≫ p.hom.app i ≫ b.inv.app i) ≫ _ = _
  rw [← cancel_mono (up.map e)]

  simp only [Category.assoc, ← ls, Iso.inv_hom_id_app_assoc]
  erw [eq]
  rw [← a.hom.naturality_assoc,
    ← Category.assoc (a.hom.app j),ns,Category.assoc]
  rw [← up.map_comp, sq, up.map_comp]

/-- If a packet pair reaches matching pencils via matching arrows,
get an identification even relative to the raw data. -/
theorem fieldSquare (t : Line ℚ d) {p q}
    (a : p ⟶ P.f.obj t) (z : q ⟶ Q.f.obj t)
    [IsIso (U.test.gen.map a)] [IsIso (T.gen.map z)] :
    ∃ i : F.h ⋙ (Studio.mk T U.heart G R).seen L m Y q ≅ U.seen L m Y p,
      ((ofMap F).seq (studio (Studio.mk T U.heart G R) L m Y q)).Gel
        (studio U L m Y p) i ∧
      ∀ j d e u f,
        R.map (g.obj j) z ≫ (matchUp.iso j t d).hom = f ≫ U.roll.map j a →
          i.hom.app (((U.stage L).gen m).obj j) ≫ (l.iso j p e).hom =
          ((Studio.mk T U.heart G R).seen L m Y q).map (w.hom.app j) ≫
            (n.iso (g.obj j) q u).hom ≫ Y.up.map f := by
  obtain ⟨i,gel,eq⟩ := reelSquare v k w matchUp y l n hi cov cost t
  have := U.isIso_seenArrow L m Y a
  have := (Studio.mk T U.heart G R).isIso_seenArrow L m Y z
  let A := asIso ((Studio.mk T U.heart G R).seenArrow L m Y z)
  let B := asIso (U.seenArrow L m Y a)
  exact ⟨isoWhiskerLeft F.h A ≪≫ i ≪≫ B.symm,
    ((peerLift (ofMap ((Studio.mk T U.heart G R).look Y L m)) (asIso (T.gen.map z)) A
      rfl).pre (ofMap F)).trans
      (gel.trans (peerLift (ofMap (U.look Y L m)) (asIso (U.test.gen.map a)) B rfl).symm),
    fun j d e u f k =>
    leave Y.up F.h _ A B i (w.hom.app j)
      (l.iso j _ e) (l.iso j _ d) (n.iso _ _ u) (n.iso _ _ (matchUp.live d))
      _ _ f _ k (l.seenArrow_iso j a _ _) (n.seenArrow_iso _ z _ _) (eq j d)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Studio
