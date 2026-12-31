module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Calibrate

/-! # Calibrating to observation -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Probe Emission

/-- Transport a comparison iso through changes on both sides. -/
def retie {D E A B : Type} [Category D] [Category E] [Category A] [Category B]
    {F : A ⥤ B} {G : A ⥤ D} {H : B ⥤ D}
    {W : D ⥤ E} {x : A ⥤ E} {y : B ⥤ E}
    (u : G ⋙ W ≅ x) (v : H ⋙ W ≅ y)
    (e : G ≅ F ⋙ H) : x ≅ F ⋙ y :=
  u.symm ≪≫ Functor.isoWhiskerRight e W ≪≫ Functor.isoWhiskerLeft F v

section retie

variable {T D C A B : Type} [Category D] [Category T] [Category C] [Category A] [Category B]
variable {F : A ⥤ B} {G : A ⥤ D} {H : B ⥤ D}
variable {W : D ⥤ (T ⥤ C)} {x : A ⥤ (T ⥤ C)} {y : B ⥤ (T ⥤ C)}

theorem retie_app (u : G ⋙ W ≅ x) (v : H ⋙ W ≅ y) (e : G ≅ F ⋙ H)
    {a b} (f : F.obj a ⟶ b) :
    u.hom.app a ≫ (retie u v e).hom.app a ≫ y.map f =
    W.map (e.hom.app a ≫ H.map f) ≫ v.hom.app b := by
  rw [Functor.map_comp, Category.assoc]
  change _ ≫ (u.inv.app a ≫ W.map (e.hom.app a) ≫ v.hom.app _) ≫ _ = _
  erw [Category.assoc, Iso.hom_inv_id_app_assoc, Category.assoc, ← v.hom.naturality]
  rfl

theorem retie_test (u : G ⋙ W ≅ x) (v : H ⋙ W ≅ y) (e : G ≅ F ⋙ H)
    {a b} {f : F.obj a ⟶ b} {t : T} {i j : C}
    {xx : (x.obj a).obj t ⟶ i} {yy : (y.obj b).obj t ⟶ j} {z : i ⟶ j}
    (h : (W.map (e.hom.app a ≫ H.map f)).app t ≫ (v.hom.app b).app t ≫ yy =
       ((u.hom.app a).app t ≫ xx) ≫ z) :
    ((retie u v e).hom.app a).app t ≫ (y.map f).app t ≫ yy = xx ≫ z := by
  rw [← cancel_epi ((u.hom.app a).app t)]
  erw [← Category.assoc _ _ yy, ← Category.assoc _ _ yy,
    ← NatTrans.comp_app, ← NatTrans.comp_app,
    retie_app, NatTrans.comp_app, Category.assoc, h, Category.assoc]

end retie

variable {A B : DGCat.{0}} [Stable A] [Stable B]
variable {P : Price A.triCat} {Q : Price B.triCat} {F : A ⟶ B}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {M : Metal}
variable {G H : Graph} {X : G.Rep A.Obj} {Y : H.Rep B.Obj}
variable {j : Light A M d} {k : Light B M d}
variable {R : Roll G (Line ℚ d) M.C.Obj} {R' : Roll H (Line ℚ d) M.C.Obj}
variable {S : Signal G H}
variable [PricingAPI] [PrismLaw]
variable {a b r : ℝ} {w : σ → ℂ}

variable {x : A.Obj ⥤ (Line ℚ d ⥤ M.C.Obj)} {y : B.Obj ⥤ (Line ℚ d ⥤ M.C.Obj)}

theorem Cord.stretch (m : M.Good)
    (dP : Cord P X) (f : F.Shows P Q r)
    (src : j.Shows P (M.tariff m d w) a) (tgt : k.Shows Q (M.tariff m d w) b)
    (pos : (M.portrait d).Positive R)
    (pos' : (M.portrait d).Positive R')
    (u : j.h ⋙ (M.portrait d).view ≅ x) (v : k.h ⋙ (M.portrait d).view ≅ y)
    (xx : R.Frame (X.post x)) (yy : R'.Frame (Y.post y))
    (full : S.Full) (z : S.Yoke R R') (c : S.Carry (X.post F.h) Y) :
    ∃ e : j.h ≅ F.h ⋙ k.h, ∀ i t h h',
      ((retie u v e).hom.app (X.obj i)).app t ≫
        (y.map (c.iso i).hom).app t ≫ ((yy.vertex _).iso t h').hom =
      ((xx.vertex i).iso t h).hom ≫ (z.iso i t h h').hom := by
  obtain ⟨e,w⟩ := dP.yield m f src tgt pos pos'
    (xx.ofIso (X.postIso u)) (yy.ofIso (Y.postIso v)) full z c
  refine ⟨e, fun i t h h' => retie_test u v e ?_⟩
  exact w i t h h'

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
