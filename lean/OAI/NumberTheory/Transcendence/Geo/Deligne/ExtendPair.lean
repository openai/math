module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend
public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodPairing

/-!
# Multiplicative structure on extension
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne
open Cx

attribute [local implicit_reducible] SnPair.openF

variable {K L : Type} [Field K] [Field L] {σ : K →+* L}
variable {R : Type*} [Ring R]
variable {A : CxSh (valSite K)} {B : CxSh (valSite K)} {C : CxSh (valSite K)}
variable {P : (SNC K)ᵒᵖ ⥤ Cx} {Q : (SNC K)ᵒᵖ ⥤ Cx} {V : (SNC K)ᵒᵖ ⥤ Cx}
variable {F : (SchFT K)ᵒᵖ ⥤ Cx} {G : (SchFT K)ᵒᵖ ⥤ Cx} {H : (SchFT K)ᵒᵖ ⥤ Cx}

abbrev restrictPair (p : PairingF F G H) :
    PairingF (restrictBasis F) (restrictBasis G) (restrictBasis H) :=
  p.whisker _

def sectionsPair (p : CxSh.Pairing A B C) :
    PairingF (sectionsF A) (sectionsF B) (sectionsF C) where
  app X := p.onSection (valRep X.unop)
  naturality _ := p.maps_res _


abbrev assocPair (p : PairingF P Q V) :
    CxSh.Pairing (associated P) (associated Q) (associated V) :=
  (valSite K).assocPairing p

def extendPair (p : PairingF P Q V) :
    PairingF (extend P) (extend Q) (extend V) :=
  sectionsPair (assocPair p).god

lemma maps_germAt (p : PairingF P Q V) (W : SNC K) (v : ValPt K) (x) :
    (p.app (op W)).Maps ((assocPair p).app v)
      (germAt P W v x) (germAt Q W v x) (germAt V W v x) :=
  (valSite K).assocPairing_maps_germ p _

lemma maps_germSections (p : PairingF P Q V) :
    p.Maps (restrictPair (sectionsPair (assocPair p)))
      (germSections P) (germSections Q) (germSections V) :=
  fun W _ _ _ h a b => atPt_ext fun v x => maps_germAt p W.unop v x h a b

lemma extendPair_unit (p : PairingF P Q V) :
    p.Maps (restrictPair (extendPair p)) (unit P) (unit Q) (unit V) :=
  fun W => ((assocPair p).maps_intoCochains (valRep W.unop.U)).comp (maps_germSections p W)

lemma extendPair_bilinear [ScalarF R P] [ScalarF R Q] [ScalarF R V]
    {p : PairingF P Q V} (hp : p.Bilinear R) :
    (extendPair p).Bilinear R :=
  fun X => ((valSite K).bilinear_assocPairing p hp).onCochains (valRep X.unop)


lemma extendPair_fullUnit (p : PairingF F G H) :
    p.Maps (extendPair (restrictPair p)) (fullUnit F) (fullUnit G) (fullUnit H) := by
  have hW (W : SNC K) :
      (p.app (op W.U)).Maps ((extendPair (restrictPair p)).app (op W.U))
        ((fullUnit F).app _) ((fullUnit G).app _) ((fullUnit H).app _) := by
    rw [fullUnit_app,fullUnit_app,fullUnit_app]
    exact extendPair_unit (restrictPair p) (op W)
  intro X i j k h a b
  refine extend_ext fun W f => ?_
  rw [NatX.naturality_apply, p.naturality, hW W h,
    (extendPair (restrictPair p)).naturality, NatX.naturality_apply, NatX.naturality_apply]

section
variable {P' : (SNC K)ᵒᵖ ⥤ Cx} {Q' : (SNC K)ᵒᵖ ⥤ Cx} {V' : (SNC K)ᵒᵖ ⥤ Cx}

lemma extendPair_maps {p : PairingF P Q V} {q : PairingF P' Q' V'}
    {a b c} (h : p.Maps q a b c) :
    (extendPair p).Maps (extendPair q) (extendMap a) (extendMap b) (extendMap c) :=
  fun X => ((valSite K).maps_assocPairing p q h).onCochains (valRep X.unop)


lemma extendPair_assoc
    {p : PairingF P Q V} {q : PairingF V P' V'}
    {p' : PairingF Q P' Q'} {q' : PairingF P Q' V'}
    (h : ∀ W, (p.app W).Assoc (q.app W) (p'.app W) (q'.app W)) (X) :
    ((extendPair p).app X).Assoc ((extendPair q).app X)
      ((extendPair p').app X) ((extendPair q').app X) :=
  ((valSite K).assoc_assocPairing p q p' q' h).onCochains (valRep X.unop)

end

variable {P' : (SNC L)ᵒᵖ ⥤ Cx} {Q' : (SNC L)ᵒᵖ ⥤ Cx} {V' : (SNC L)ᵒᵖ ⥤ Cx}

lemma germAt_surj₂ (p : ValPt K) {i j : ℤ}
    (x : ((associated P).stalk p).E i) (y : ((associated Q).stalk p).E j) :
    ∃ (W : SNC K), ∃ z a b, (germAt P W p z).f i a = x ∧ (germAt Q W p z).f j b = y :=
  (valSite K).cxGerm_surj₂ P Q i j x y


lemma assocPair_mapsOver {p : PairingF P Q V} {q : PairingF P' Q' V'}
    {a : BasisOver σ P P'} {b : BasisOver σ Q Q'} {c : BasisOver σ V V'}
    (h : p.Maps (q.whisker _) a b c) :
    (assocPair p).MapsArrow (assocPair q)
      (assocOver a).arrow (assocOver b).arrow (assocOver c).arrow := by
  refine ⟨rfl,rfl,?_⟩
  change ∀ v : ValPt L, ((assocPair p).app (v.restrict σ)).Maps ((assocPair q).app v)
    ((assocOver a).app _) ((assocOver b).app _) ((assocOver c).app _)
  intro v i j k e x y
  obtain ⟨W,z,s,t,rfl,rfl⟩ := germAt_surj₂ (v.restrict σ) x y
  rw [← maps_germAt p W _ z e, assocOver_germ,assocOver_germ,assocOver_germ,h _ e]
  exact maps_germAt q _ _ _ e _ _

lemma extendPair_mapsOver {p : PairingF P Q V} {q : PairingF P' Q' V'}
    {a : BasisOver σ P P'} {b : BasisOver σ Q Q'} {c : BasisOver σ V V'}
    (h : p.Maps (q.whisker _) a b c) :
    (extendPair p).Maps ((extendPair q).whisker _)
      (extendOver σ a) (extendOver σ b) (extendOver σ c) :=
  fun X => (assocPair_mapsOver h).onCochains (bcPiece σ X.unop)

end OAI.NumberTheory.Transcendence.Deligne
