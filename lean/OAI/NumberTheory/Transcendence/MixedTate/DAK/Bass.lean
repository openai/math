module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsModel
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Global
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Line

/-!
# Laurent extension via the torus cylinder, and Bass splitting
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory

variable {k : Type} [Field k]

abbrev Reg (X : SmFT k) := Γ(X.X, ⊤)

abbrev reg {X Y : SmFT k} (f : X ⟶ Y) : Reg Y →+* Reg X := f.base.hom.appTop.hom

lemma reg_comp {X Y Z : SmFT k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reg (f ≫ g) = (reg f).comp (reg g) := rfl

namespace Plus

abbrev structureMap (X : SmFT k) : k →+* Reg X := Sp.adj X.π

lemma structure_map (X : SmFT k) :
    X.X.toSpecΓ ≫ Sp.map (structureMap X) = X.π :=
  Sp.adj.symm_apply_apply X.π

lemma smooth (X : SmFT k) [IsAffine X.X] :
    (structureMap X).Smooth := by
  have e := (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (structureMap X)))
  apply e.mp
  change Smooth (Sp.map _)
  rw [show Sp.map (structureMap X) = inv X.X.toSpecΓ ≫ X.π from
    (IsIso.eq_inv_comp _).mpr (structure_map X)]
  infer_instance

lemma extend {X : SmFT k} [IsAffine X.X]
    {Z W : Scheme} {a : Z ⟶ W} {b : Z ⟶ X.X} {p : W ⟶ Sp k}
    (pb : IsPullback a b p X.π)
    {R : Type} [CommRing R] {i : Reg X →+* R} {c : Sp R ⟶ W}
    (pb' : IsPullback c (Sp.map i) p (Sp.map (structureMap X))) :
    ∃ (f : R →+* Γ(Z, ⊤)), Bijective f ∧ f.comp i = b.appTop.hom ∧
      ∀ (u : R) (z : Γ(W, ⊤)), Sp.global u = c.appTop z → f u = a.appTop z := by
  have isoPb : IsPullback X.π X.X.toSpecΓ (𝟙 _) (Sp.map (structureMap X)) :=
    IsPullback.of_vert_isIso ⟨by rw [structure_map, Category.comp_id]⟩
  have pb := pb.paste_vert isoPb
  rw [Category.comp_id] at pb
  let e := IsPullback.isoIsPullback _ _ pb pb'
  have fst : e.hom ≫ c = a := IsPullback.isoIsPullback_hom_fst _ _ pb pb'
  have snd : e.hom ≫ Sp.map i = b ≫ X.X.toSpecΓ :=
    IsPullback.isoIsPullback_hom_snd _ _ pb pb'
  refine ⟨Sp.adj e.hom, ?_, ?_, ?_⟩
  · have : Bijective e.hom.appTop := (ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs (IsIso (Scheme.Γ.map e.hom.op)))
    exact this.comp Sp.global.bijective
  · ext x
    rw [RingHom.comp_apply, ← Sp.adj_comp_map, snd, Sp.adj_comp, Sp.adj_toSpecΓ]
    rfl
  · intro u z h
    rw [Sp.adj_apply, h, ← Scheme.Hom.comp_appTop_apply, fst]

open SmFT

abbrev cylinder (X : SmFT k) := (SmFT.torus k).prod X

def coordinate (X : SmFT k) : (Reg (cylinder X))ˣ :=
  (fst _ _).base.hom.unitMap (Gm.coord k)

lemma laurent (X : SmFT k) [IsAffine X.X] :
    ∃ (f : LaurentPolynomial (Reg X) →+* Reg (cylinder X)), Bijective f ∧
      f.comp LaurentPolynomial.C = reg (snd _ _) ∧
      Units.map f.toMonoidHom (laurentUnit _) = coordinate X := by
  obtain ⟨f,b,e,w⟩ := extend (X := X) (SFT.prod_pb (Gm k) _)
    (Gm.cart (Sp.map (structureMap X))).pb
  exact ⟨f,b,e,Units.ext <| w _ (Gm.coord k) (Gm.cart_coord_val _).symm⟩

lemma polynomial (X : SmFT k) [IsAffine X.X] :
    ∃ (f : Polynomial (Reg X) →+* Reg (X.prod (SmFT.line k))), Bijective f ∧
      f.comp Polynomial.C = reg (fst _ _) := by
  obtain ⟨f,b,e,-⟩ := extend (X := X) (SFT.prod_pb _ (A1 k)).flip
    (A1.cart (Sp.map (structureMap X))).pb
  exact ⟨f,b,e⟩

variable {U V : SmFT k}

@[implicit_reducible]
def left (U : SmFT k) : SmFT k ⥤ SmFT k where
  obj X := U.prod X
  map f := prodMap (𝟙 U) f
  map_id _ := prodMap_id _ _
  map_comp _ _ := by rw [← prodMap_comp, Category.id_comp]

def leftMap (h : U ⟶ V) : left U ⟶ left V where
  app X := prodMap h (𝟙 X)
  naturality _ _ _ := by
    simp only [left, ← prodMap_comp, Category.id_comp, Category.comp_id]

abbrev G (k : Type) [Field k] := SmFT.torus k

variable (k)

/-- Cylinder. -/
abbrev cy := left (G k)

def zero : G k ⟶ G k :=
  toBase _ ≫ torusPt 1

def collapse : cy k ⟶ cy k := leftMap (zero k)

variable {k}

lemma zero_coord : (zero k).base.hom.unitMap (Gm.coord k) = 1 := by
  rw [zero, comp_base, SFT.comp_hom, Scheme.Hom.comp_unitMap, torusPt_base,
    Gm.sectionOf_coord, map_one, map_one]

lemma collapse_coord (X : SmFT k) :
    ((collapse k).app X).base.hom.unitMap (coordinate X) = 1 := by
  rw [coordinate, ← Scheme.Hom.comp_unitMap, ← SFT.comp_hom, ← comp_base]
  change ((prodMap (zero k) (𝟙 X)) ≫ _).base.hom.unitMap _ = _
  rw [prodMap_fst, comp_base, SFT.comp_hom, Scheme.Hom.comp_unitMap, zero_coord, map_one]

lemma cy_coord {X Y : SmFT k} (f : X ⟶ Y) :
    ((cy k).map f).base.hom.unitMap (coordinate Y) = coordinate X := by
  rw [coordinate, ← Scheme.Hom.comp_unitMap, ← SFT.comp_hom, ← comp_base]
  change ((prodMap (𝟙 _) f) ≫ _).base.hom.unitMap _ = _
  rw [prodMap_fst,Category.comp_id]; rfl

end Plus

abbrev Theory (k : Type) [Field k] (M : RingKModel) := globalize k M.K

namespace Plus
open SmFT

variable (k) (M : RingKModel)

def constK : Theory k M ⟶ (cy k).op ⋙ Theory k M where
  app X := M.map (reg (snd _ X.unop))
  naturality _ _ f := by
    have e := prodMap_snd (𝟙 (G k)) f.unop
    exact (M.map_comp _ _).symm.trans
      ((congrArg (fun p => M.map (reg p)) e.symm).trans (M.map_comp _ _))

def reset : ((cy k).op ⋙ Theory k M) ⟶ ((cy k).op ⋙ Theory k M) :=
  Functor.whiskerRight (NatTrans.op (collapse k)) _

def loop : Cx.shiftF ((cy k).op ⋙ Theory k M) 1 ⟶ ((cy k).op ⋙ Theory k M) where
  app X := M.loop (coordinate X.unop)
  naturality _ _ f := by
    have h := M.loop_nat (reg ((cy k).map f.unop)) (coordinate _)
    rw [show Units.map _ (coordinate _) = _ from cy_coord f.unop] at h
    exact h.symm

def bass : Cx.shiftF (Theory k M) 1 ⟶ (cy k).op ⋙ Theory k M :=
  Cx.shiftF.map (constK k M) 1 ≫ loop k M

lemma constK_reset : constK k M ≫ reset k M = constK k M := by
  refine NatTrans.ext (funext fun X => ?_)
  exact (M.map_comp _ _).symm.trans
    (congrArg (fun p => M.map (reg p))
      ((prodMap_snd (zero k) (𝟙 X.unop)).trans (Category.comp_id _)))

lemma bass_reset : bass k M ≫ reset k M = 0 := by
  have e : loop k M ≫ reset k M = 0 := by
    refine NatTrans.ext (funext fun X => ?_)
    have h := M.loop_nat (reg ((collapse k).app X.unop)) (coordinate _)
    rw [show Units.map _ (coordinate _) = _ from collapse_coord _, M.loop_one, Limits.comp_zero] at h
    exact h
  rw [bass, Category.assoc, e, Limits.comp_zero]

variable {k}

lemma map_qiso {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Bijective f) :
    (M.map f).Qiso := by
  have : IsIso (CommRingCat.ofHom f) := (ConcreteCategory.isIso_iff_bijective _).mpr hf
  exact Cx.iso_qiso (M.K.mapIso (asIso (CommRingCat.ofHom f)))

open Opposite

theorem bass_split (X : SmFT k) [IsAffine X.X] (i : ℤ) :
    Bijective fun p : _ × _ =>
      ((constK k M).app (op X)).H i p.1 + ((bass k M).app (op X)).H i p.2 := by
  obtain ⟨f,hf,e,w⟩ := laurent X
  have a : (constK k M).app (op X) = M.map LaurentPolynomial.C ≫ M.map f :=
    (congrArg M.map e.symm).trans (M.map_comp _ _)
  have b : (bass k M).app (op X) = M.bass (Reg X) ≫ M.map f := by
    rw [RingKData.bass, Category.assoc, M.loop_nat, w, ← Category.assoc]
    exact congrArg (fun g => Cx.Hom.shift g 1 ≫ M.loop (coordinate X)) a
  rw [a,b]
  change Bijective fun p : _ × _ => (M.map LaurentPolynomial.C ≫ M.map f).H i p.1 +
    (M.bass (Reg X) ≫ M.map f).H i p.2
  rw [Cx.comp_H,Cx.comp_H]
  simp only [AddMonoidHom.comp_apply, ← map_add]
  exact (map_qiso M f hf i).comp (M.bass_iso (smooth X) i)

theorem line_qiso (X : SmFT k) [IsAffine X.X] :
    ((Theory k M).map (fst X (line k)).op).Qiso := by
  obtain ⟨f,hf,e⟩ := polynomial X
  change (M.map (reg (fst X (line k)))).Qiso
  rw [← e, M.map_comp]
  exact (map_qiso M f hf).comp (M.polynomial (smooth X))

end Plus
end OAI.NumberTheory.Transcendence.MixedTate.DAK
