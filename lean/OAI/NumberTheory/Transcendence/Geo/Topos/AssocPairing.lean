module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.Tower

/-!
# Construct pairings from presheaves

`Site.assocPairing`, `CxSh.Pairing.ofPresheaf`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Opposite

variable {R : Site} {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {X' : CxSh S} {Y' : CxSh S} {Z' : CxSh S}
variable {A : CxSh T} {B : CxSh T} {C : CxSh T}
variable {K : Type*} [Ring K]

namespace Site

variable (S) {p : S.pt} {U : S.Obj}

@[implicit_reducible]
def cxForget {S : Site} (F : S.Objᵒᵖ ⥤ Cx) (i) := Cx.familyAt F i ⋙ forget _

section
variable (F : S.Objᵒᵖ ⥤ Cx) (G : S.Objᵒᵖ ⥤ Cx) (H : S.Objᵒᵖ ⥤ Cx)
local infixl:80 " ♭ " => cxForget

lemma cxGerm_surj₂ (i j) (x : ((S.assocCx F).stalk p).E i)
    (y : ((S.assocCx G).stalk p).E j) :
    ∃ (U : S.Obj) (u : S.ptOver U p), ∃ a b, (S.cxGerm F u).f i a = x ∧ (S.cxGerm G u).f j b = y :=
  S.germ_surj₂ (F ♭ i) (G ♭ j) x y

lemma cxGerm_surj₃ (i j k) (x : ((S.assocCx F).stalk p).E i)
    (y : ((S.assocCx G).stalk p).E j) (z : ((S.assocCx H).stalk p).E k) :
    ∃ (U : S.Obj) (u : S.ptOver U p), ∃ a b c,
      (S.cxGerm F u).f i a = x ∧ (S.cxGerm G u).f j b = y ∧ (S.cxGerm H u).f k c = z :=
  S.germ_surj₃ (F ♭ i) (G ♭ j) (H ♭ k) x y z

lemma assocCx_map₂ {Z : S.pt → Type*} {z : Sheets Z} (i j)
    {m : ∀ p, ((S.assocCx F).stalk p).E i → ((S.assocCx G).stalk p).E j → Z p}
    (h : ∀ U a b, z.Good (U := U)
      (fun p u => m p ((S.cxGerm F u).f i a) ((S.cxGerm G u).f j b))) :
    ((S.assocCx F).sheets i).Map₂ ((S.assocCx G).sheets j) z m :=
  S.assoc_map₂ (F ♭ i) (G ♭ j) h

variable {F G H} (P : Cx.PairingF F G H)
variable {i j k : ℤ}

def assocPairFn (p : S.pt) (h : i+j=k) :
    ((S.assocCx F).stalk p).E i → ((S.assocCx G).stalk p).E j → ((S.assocCx H).stalk p).E k :=
  S.germLift₂ (F ♭ i) (G ♭ j)
    (fun U u a b => (S.cxGerm H u).f k ((P.app (op U)).f h a b))
    (by
      intro U V g y a b
      change (S.cxGerm H y).f k ((P.app _).f h ((F.map g.op).f i a) ((G.map g.op).f j b)) = _
      rw [← P.naturality g.op h, cxGerm_map])

lemma assocPairFn_germ (h : i+j=k) (u : S.ptOver U p) (a b) :
    S.assocPairFn P p h ((S.cxGerm F u).f i a) ((S.cxGerm G u).f j b) =
      (S.cxGerm H u).f k ((P.app (op U)).f h a b) := by
  rw [assocPairFn]; exact S.germLift₂_germ (F ♭ i) (G ♭ j) _ _ u a b

def assocPairing : CxSh.Pairing (S.assocCx F) (S.assocCx G) (S.assocCx H) where
  app p := {
    f {i j k} h := Cx.biAdd (S.assocPairFn P p h)
      (by
        intro x z y
        obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.cxGerm_surj₃ F F G i i j x z y
        rw [← map_add, assocPairFn_germ, assocPairFn_germ, assocPairFn_germ]
        simp)
      (by
        intro x y z
        obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.cxGerm_surj₃ F G G i j j x y z
        rw [← map_add, assocPairFn_germ, assocPairFn_germ, assocPairFn_germ]
        simp)
    leibniz h hi hj hk x y := by
      obtain ⟨_,_,_,_,rfl,rfl⟩ := S.cxGerm_surj₂ F G _ _ x y
      simp only [Cx.biAdd_apply]
      rw [assocPairFn_germ, Cx.Hom.comm, Cx.Hom.comm, Cx.Hom.comm,
        assocPairFn_germ, assocPairFn_germ, Cx.Pairing.leibniz _ h hi hj hk, map_add, map_zsmul] }
  map h := S.assocCx_map₂ F G _ _ fun U a b =>
    (S.cxGerm_good H _ ((P.app (op U)).f h a b)).congr
      (fun _ u => (S.assocPairFn_germ P h u a b).symm)

lemma assocPairing_germ (h : i+j=k) (u : S.ptOver U p) (a b) :
    ((S.assocPairing P).app p).f h ((S.cxGerm F u).f i a) ((S.cxGerm G u).f j b) =
      (S.cxGerm H u).f k ((P.app (op U)).f h a b) :=
  S.assocPairFn_germ P h u a b

lemma assocPairing_maps_germ (u : S.ptOver U p) :
    (P.app (op U)).Maps ((S.assocPairing P).app p)
      (S.cxGerm F u) (S.cxGerm G u) (S.cxGerm H u) :=
  fun _ _ _ h a b => (S.assocPairing_germ P h u a b).symm

lemma assocPairing_maps_unit :
    P.Maps (S.assocPairing P).presheaf (S.assocUnit F) (S.assocUnit G) (S.assocUnit H) :=
  fun _ _ _ _ h a b => CxSh.section_ext fun _ u => S.assocPairing_maps_germ P u h a b

lemma assocPairing_flip : S.assocPairing P.flip = (S.assocPairing P).flip := by
  ext p i j k h x y
  obtain ⟨_,_,_,_,rfl,rfl⟩ := S.cxGerm_surj₂ G F _ _ x y
  simp [assocPairing_germ]

variable {F' : S.Objᵒᵖ ⥤ Cx} {G' : S.Objᵒᵖ ⥤ Cx} {H' : S.Objᵒᵖ ⥤ Cx}

lemma maps_assocPairing (Q : Cx.PairingF F' G' H') {a b c} (h : P.Maps Q a b c) :
    (S.assocPairing P).Maps (S.assocPairing Q)
      (S.assocMap F a) (S.assocMap G b) (S.assocMap H c) := by
  intro p i j k e x y
  obtain ⟨_,_,_,_,rfl,rfl⟩ := S.cxGerm_surj₂ F G _ _ x y
  simp only [assocPairing_germ, assocMap_germ, h _ e]

lemma assoc_assocPairing
    (Q : Cx.PairingF H F' H') (P' : Cx.PairingF G F' G') (Q' : Cx.PairingF F G' H')
    (h : ∀ U, (P.app U).Assoc (Q.app U) (P'.app U) (Q'.app U)) :
    (S.assocPairing P).Assoc (S.assocPairing Q) (S.assocPairing P') (S.assocPairing Q') := by
  intro p _ _ _ _ _ _ e₁ e₂ e₃ x y z
  obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := S.cxGerm_surj₃ F G F' _ _ _ x y z
  simp only [assocPairing_germ, h _ e₁ e₂ e₃]

variable [Cx.ScalarF K H]

lemma leftLinear_assocPairing [Cx.ScalarF K F] (h : ∀ U, (P.app U).LeftLinear K) :
    (S.assocPairing P).LeftLinear K := by
  intro p i j k e r x y
  obtain ⟨_,u,_,_,rfl,rfl⟩ := S.cxGerm_surj₂ F G _ _ x y
  rw [← S.cxGerm_linear F u _ r, assocPairing_germ, assocPairing_germ,
    h _ e, S.cxGerm_linear H u _ r]

lemma rightLinear_assocPairing [Cx.ScalarF K G] (h : ∀ U, (P.app U).RightLinear K) :
    (S.assocPairing P).RightLinear K := by
  intro p i j k e r x y
  obtain ⟨_,u,_,_,rfl,rfl⟩ := S.cxGerm_surj₂ F G _ _ x y
  rw [← S.cxGerm_linear G u _ r, assocPairing_germ, assocPairing_germ,
    h _ e, S.cxGerm_linear H u _ r]

lemma bilinear_assocPairing [Cx.ScalarF K F] [Cx.ScalarF K G] (h : P.Bilinear K) :
    (S.assocPairing P).Bilinear K :=
  CxSh.Pairing.bilinear (S.leftLinear_assocPairing P (fun U => (h U).left))
    (S.rightLinear_assocPairing P (fun U => (h U).right))

end
end Site

namespace CxSh

def toAssoc (X : CxSh S) : X.Hom (S.assocCx X.presheaf) :=
  .ofPresheaf (S.assocUnit X.presheaf)

def fromAssoc (X : CxSh S) : (S.assocCx X.presheaf).Hom X :=
  S.liftHom X.presheaf (.id X.presheaf)

lemma presheaf_toAssoc (X : CxSh S) : X.toAssoc.presheaf = S.assocUnit X.presheaf :=
  Hom.presheaf_ofPresheaf _

variable {U : S.Obj} {p : S.pt}

lemma toAssoc_eval (X : CxSh S) (u : S.ptOver U p) (i a) :
    (X.toAssoc.app p).f i ((X.chartEval u).f i a) =
      (S.cxGerm X.presheaf u).f i a :=
  congrArg (fun k =>
    ((S.assocCx X.presheaf).chartEval u).f i ((Cx.NatX.app k (op U)).f i a))
    (presheaf_toAssoc X)

lemma fromAssoc_germ (X : CxSh S) (u : S.ptOver U p) (i a) :
    (X.fromAssoc.app p).f i ((S.cxGerm X.presheaf u).f i a) =
      (X.chartEval u).f i a := rfl

lemma fromAssoc_toAssoc (X : CxSh S) : X.fromAssoc.comp X.toAssoc = .id X := by
  apply Hom.presheaf_injective
  change X.fromAssoc.presheaf.comp X.toAssoc.presheaf = Cx.NatX.id _
  rw [presheaf_toAssoc]
  exact S.liftHom_unit X.presheaf (.id X.presheaf)

lemma toAssoc_fromAssoc (X : CxSh S) : X.toAssoc.comp X.fromAssoc = .id _ :=
  S.from_assocCx_ext X.presheaf fun _ _ x i s => X.toAssoc_eval x i s

namespace Pairing

variable (P : Cx.PairingF X.presheaf Y.presheaf Z.presheaf)

def ofPresheaf : Pairing X Y Z :=
  ((S.assocPairing P).pre X.toAssoc Y.toAssoc).post Z.fromAssoc

lemma maps_ofPresheaf_eval (u : S.ptOver U p) :
    (P.app (op U)).Maps ((ofPresheaf P).app p)
      (X.chartEval u) (Y.chartEval u) (Z.chartEval u) := by
  intro i j k h a b
  simp [ofPresheaf]
  rw [toAssoc_eval, toAssoc_eval, Site.assocPairing_germ, fromAssoc_germ]

lemma onSection_ofPresheaf_chart (W : S.Obj) :
    (ofPresheaf P).onSection (S.yon W) = P.app (op W) := by
  ext i j k h a b
  exact section_ext fun _ u => (maps_ofPresheaf_eval P u h a b).symm

lemma presheaf_ofPresheaf : (ofPresheaf P).presheaf = P :=
  Cx.PairingF.ext (funext fun _ => onSection_ofPresheaf_chart P _)

lemma onSection_ofPresheaf {U : Sh S}
    (Q : Cx.Pairing (X.sectionCx U) (Y.sectionCx U) (Z.sectionCx U))
    (h : ∀ W (v : (S.yon W).Hom U),
      Q.Maps (P.app (op W)) (X.res v) (Y.res v) (Z.res v)) :
    (ofPresheaf P).onSection U = Q := by
  ext i j k e a b
  exact section_ext_charts fun W v => by
    rw [(ofPresheaf P).maps_res v e, h W v e, onSection_ofPresheaf_chart]

lemma presheaf_injective : Function.Injective (presheaf : Pairing X Y Z → _) :=
  fun _ _ e => ext_onSection fun W => congrArg (fun P => Cx.PairingF.app P (op W)) e

lemma ofPresheaf_presheaf (P : Pairing X Y Z) : ofPresheaf P.presheaf = P :=
  presheaf_injective (presheaf_ofPresheaf _)

end Pairing

lemma chartEval_surj₃ (X : CxSh S) (Y : CxSh S) (Z : CxSh S)
    (i j k) (x : (X.stalk p).E i) (y : (Y.stalk p).E j) (z : (Z.stalk p).E k) :
    ∃ (W : S.Obj) (u : S.ptOver W p), ∃ a b c,
      (X.chartEval u).f i a = x ∧ (Y.chartEval u).f j b = y ∧ (Z.chartEval u).f k c = z := by
  obtain ⟨U,u,a,b,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  obtain ⟨W,w,g,rfl,c,rfl⟩ := Z.chartEval_surj_over k z u
  exact ⟨_,_,_,_,_,X.chartEval_res g w i a,Y.chartEval_res g w j b,rfl⟩

namespace Pairing

variable {P : Pairing X Y Z}

lemma assoc_of_section {Q : Pairing Z X' Z'} {P' : Pairing Y X' Y'} {Q' : Pairing X Y' Z'}
    (h : ∀ W, (P.onSection (S.yon W)).Assoc (Q.onSection (S.yon W))
      (P'.onSection (S.yon W)) (Q'.onSection (S.yon W))) :
    P.Assoc Q P' Q' := by
  intro p _ _ _ _ _ _ e g k x y z
  obtain ⟨W,u,a,b,c,rfl,rfl,rfl⟩ := X.chartEval_surj₃ Y X' _ _ _ x y z
  exact congrArg ((Z'.chartEval u).f _) (h W e g k a b c)

lemma leftLinear_of_section [Z.Scalar K] [X.Scalar K]
    (h : ∀ W, (P.onSection (S.yon W)).LeftLinear K) : P.LeftLinear K := by
  intro p i j k e r x y
  obtain ⟨W,u,a,b,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  exact congrArg ((Z.chartEval u).f k) (h W e r a b)

lemma rightLinear_of_section [Z.Scalar K] [Y.Scalar K]
    (h : ∀ W, (P.onSection (S.yon W)).RightLinear K) : P.RightLinear K := by
  intro p i j k e r x y
  obtain ⟨W,u,a,b,rfl,rfl⟩ := X.chartEval_surj₂ Y i j x y
  exact congrArg ((Z.chartEval u).f k) (h W e r a b)

lemma dga_of_section {P : Pairing X X X} {e : X.globalCx.E 0}
    (h : ∀ W, (P.onSection (S.yon W)).DGA ((X.globalRes (S.yon W)).f 0 e)) :
    P.DGA e := by
  intro p
  refine { assoc := assoc_of_section (fun W => (h W).assoc) p
           cycle_one := ?_, one_mul := ?_, mul_one := ?_ }
  · obtain ⟨W,⟨u⟩⟩ := S.inhabited p
    exact congrArg ((X.chartEval u).f _) (h W).cycle_one
  · intro i x
    obtain ⟨W,u,a,rfl⟩ := X.chartEval_surj i x
    exact congrArg ((X.chartEval u).f i) ((h W).one_mul a)
  · intro i x
    obtain ⟨W,u,a,rfl⟩ := X.chartEval_surj i x
    exact congrArg ((X.chartEval u).f i) ((h W).mul_one a)

end Pairing
end CxSh
end OAI.NumberTheory.Transcendence
