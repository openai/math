module

public import OAI.NumberTheory.Transcendence.Deep.LDR.PA
public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.Fil
public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete

/-!
# Universal PD functor for pre-log algebras

`U L B` is a Cx-valued functor. We take associated log before
feeding the pre-log algebra to the universal tray over the basic tray.

* `P.u L`, `f.u L`: the trays
* `UOver`, `UMap`: changes of base
* `eval`: map into T.plus, given compatible residue map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.LDR

open CategoryTheory
open Tray (basic basicRing basicMap)

variable {B C : Type} [CommRing B] [CommRing C]
    {P Q R : PA B} {P' Q' : PA C} {T S : Tray.{0}} {L : ℕ}

/-! ## PA-valued tray source and residue -/

abbrev src (b : (basic B).Hom T) : PA B :=
  ⟨T.src, b.f0.comp (Tray.basicEquiv B).toRingHom⟩

abbrev residue (b : (basic B).Hom T) : PA B :=
  ⟨T.res, b.res.ring.comp (basicRing B).toRingHom⟩

def red (b : (basic B).Hom T) : src b ⟶ residue b :=
  ⟨T.red, RingHom.ext (fun _ => (b.res_red_ring _).symm)⟩

@[simp] lemma red_toHom (b : (basic B).Hom T) : (red b).toHom = T.red := rfl

section
variable {b : (basic B).Hom T} {c : (basic C).Hom S}

def srcOver (i : B →+* C) (φ : T.Hom S) (h : φ.comp b = c.comp (basicMap i)) :
    src b ⟶ (PA.res i).obj (src c) :=
  ⟨φ.src, RingHom.ext (fun x => Tray.Hom.congr_f0 h (Tray.basicEquiv B x))⟩

def residueOver (i : B →+* C) (φ : T.Hom S) (h : φ.comp b = c.comp (basicMap i)) :
    residue b ⟶ (PA.res i).obj (residue c) :=
  ⟨φ.res, RingHom.ext fun x => by
    change φ.res.ring (b.res.ring (basicRing B x)) = c.res.ring (basicRing C (i x))
    rw [← Tray.basicMap_ring]
    have e := congrArg Tray.Hom.res h
    rw [Tray.Hom.comp_res, Tray.Hom.comp_res] at e
    exact PLRing.Hom.congr_ring e _⟩

variable (i : B →+* C) (φ : T.Hom S) (h : φ.comp b = c.comp (basicMap i))

@[simp] lemma srcOver_toHom : (srcOver i φ h).toHom = φ.src := rfl

@[simp] lemma residueOver_toHom : (residueOver i φ h).toHom = φ.res := rfl

lemma red_over :
    red b ≫ residueOver i φ h = srcOver i φ h ≫ (PA.res i).map (red c) :=
  PA.hom_ext φ.res_red

end

section
variable {b : (basic B).Hom T} {c : (basic B).Hom S}

def srcMap (φ : T.Hom S) (h : φ.comp b = c) : src b ⟶ src c :=
  ⟨φ.src, RingHom.ext (fun x => Tray.Hom.congr_f0 h (Tray.basicEquiv B x))⟩

def residueMap (φ : T.Hom S) (h : φ.comp b = c) : residue b ⟶ residue c :=
  ⟨φ.res, RingHom.ext fun x => by
    have e := congrArg Tray.Hom.res h
    rw [Tray.Hom.comp_res] at e
    exact PLRing.Hom.congr_ring e (basicRing B x)⟩

variable (φ : T.Hom S) (h : φ.comp b = c)

@[simp] lemma srcMap_toHom : (srcMap φ h).toHom = φ.src := rfl

@[simp] lemma residueMap_toHom : (residueMap φ h).toHom = φ.res := rfl

lemma red_map : red b ≫ residueMap φ h = srcMap φ h ≫ red c :=
  PA.hom_ext φ.res_red

end

namespace PA

/-! ## Associated log -/

abbrev assoc (P : PA B) : PA B := ⟨P.log.assoc.bundle, P.base⟩

def toAssoc (P : PA B) : P ⟶ P.assoc :=
  ⟨P.log.toAssoc.bundle, rfl⟩

@[simp] lemma toAssoc_ring (P : PA B) : P.toAssoc.ring = RingHom.id _ := rfl

lemma assoc_isLog (P : PA B) : P.assoc.log.IsLog := P.log.assoc_isLog

lemma toAssoc_iso (hp : P.log.IsLog) : P.toAssoc.toHom.IsIso :=
  ⟨Function.bijective_id, hp.bijective_toAssoc⟩

lemma assoc_ext' {D : PLRing} (hd : D.log.IsLog) {f g : PLRing.Hom P.assoc.toPLRing D}
    (e : f.comp P.toAssoc.toHom = g.comp P.toAssoc.toHom) : f = g := by
  have h : f.ring = g.ring := RingHom.ext (fun x => by exact PLRing.Hom.congr_ring e x)
  obtain ⟨_, f⟩ := f
  obtain ⟨_, g⟩ := g
  cases h
  cases show f = g from Prelog.Hom.assoc_ext hd (PLRing.Hom.congr_map e)
  rfl

lemma assoc_ext (hq : Q.log.IsLog) {f g : P.assoc ⟶ Q}
    (e : P.toAssoc ≫ f = P.toAssoc ≫ g) : f = g :=
  hom_ext (assoc_ext' hq (congrArg Hom.toHom e))

def Hom.liftAssoc (f : Hom P Q) (hq : Q.log.IsLog) : P.assoc ⟶ Q :=
  ⟨(f.log.liftAssoc hq).bundle, f.over⟩

@[simp] lemma liftAssoc_ring (f : P ⟶ Q) (hq : Q.log.IsLog) :
    (f.liftAssoc hq).ring = f.ring := rfl

@[reassoc (attr := simp)] lemma toAssoc_liftAssoc (f : P ⟶ Q) (hq : Q.log.IsLog) :
    P.toAssoc ≫ f.liftAssoc hq = f :=
  ext (fun _ => rfl) (f.log.liftAssoc_toAssoc hq)

def Hom.assocMap (f : Hom P Q) : P.assoc ⟶ Q.assoc :=
  (f ≫ Q.toAssoc).liftAssoc Q.assoc_isLog

@[simp] lemma assocMap_ring (f : P ⟶ Q) : f.assocMap.ring = f.ring := rfl

@[reassoc (attr := simp)] lemma toAssoc_assocMap (f : P ⟶ Q) :
    P.toAssoc ≫ f.assocMap = f ≫ Q.toAssoc := toAssoc_liftAssoc ..

@[simp] lemma assocMap_id (P : PA B) :
    (𝟙 P : P ⟶ P).assocMap = 𝟙 _ :=
  assoc_ext P.assoc_isLog (by simp)

@[simp] lemma assocMap_comp (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).assocMap = f.assocMap ≫ g.assocMap :=
  assoc_ext R.assoc_isLog (by simp)

lemma assoc_res (i : B →+* C) (f : P' ⟶ Q') :
    (((res i).map f)).assocMap = (res i).map f.assocMap := rfl

/-! ## Boundary -/

def HasBase (P : PA B) (g : (basic B).res.Hom P.toPLRing) : Prop :=
  ∀ x, g.ring (basicRing B x) = P.base x

def boundary (P : PA B) : (basic B).res.Hom P.assoc.toPLRing :=
  Tray.basicResLift P.assoc_isLog P.base

lemma boundary_ring (P : PA B) : P.assoc.HasBase P.boundary :=
  Tray.basicResLift_ring _ _

lemma HasBase.comp {g : (basic B).res.Hom P.toPLRing} (h : P.HasBase g)
    (f : P ⟶ Q) : Q.HasBase (f.toHom.comp g) :=
  fun x => (congrArg f.ring (h x)).trans (f.base x)

lemma HasBase.unique {g g' : (basic B).res.Hom P.toPLRing}
    (h : P.HasBase g) (k : P.HasBase g') (hp : P.log.IsLog) : g = g' :=
  Tray.basicRes_ext hp (fun x => (h x).trans (k x).symm)

lemma HasBase.res {g : (basic C).res.Hom P'.toPLRing}
    (h : P'.HasBase g) (i : B →+* C) :
    ((res i).obj P').HasBase (g.comp (basicMap i).res) := by
  intro x
  change g.ring ((basicMap i).res.ring _) = _
  rw [Tray.basicMap_ring, h]
  rfl

lemma boundary_natural (f : P ⟶ Q) :
    f.assocMap.toHom.comp P.boundary = Q.boundary :=
  (P.boundary_ring.comp _).unique Q.boundary_ring Q.assoc_isLog

lemma boundary_over (i : B →+* C) (f : P ⟶ (res i).obj P') :
    f.assocMap.toHom.comp P.boundary = P'.boundary.comp (basicMap i).res :=
  (P.boundary_ring.comp _).unique (P'.boundary_ring.res i) P'.assoc_isLog

lemma boundary_natural_id (f : P ⟶ Q) :
    f.assocMap.toHom.comp P.boundary = Q.boundary.comp (Tray.Hom.id (basic B)).res :=
  (boundary_natural f).trans (by rw [Tray.Hom.id_res]; rfl)

/-! ## U trays -/

abbrev u (P : PA B) (L : ℕ) : Tray := (basic B).U L P.boundary

def Hom.u (f : Hom P Q) (L : ℕ) : (P.u L).Hom (Q.u L) :=
  Tray.U.map le_rfl (.id _) f.assocMap.toHom (boundary_natural_id f)

def uOver (L : ℕ) (i : B →+* C) (f : P ⟶ (res i).obj P') :
    (P.u L).Hom (P'.u L) :=
  Tray.U.map le_rfl (basicMap i) f.assocMap.toHom (boundary_over i f)

@[simp] lemma u_id (L) (P : PA B) :
    (𝟙 P : P ⟶ P).u L = .id _ :=
  (Tray.U.map_congr rfl (congrArg Hom.toHom (P.assocMap_id))).trans (Tray.U.map_id ..)

lemma u_comp (L) (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).u L = (g.u L).comp (f.u L) := by
  unfold Hom.u
  rw [Tray.U.comp_map]
  exact Tray.U.map_congr rfl (congrArg Hom.toHom (assocMap_comp ..))

lemma uOver_pre (L) (i : B →+* C) (f : P ⟶ Q) (g : Q ⟶ (res i).obj P') :
    uOver L i (f ≫ g) = (uOver L i g).comp (f.u L) := by
  unfold uOver Hom.u
  rw [Tray.U.comp_map]
  exact Tray.U.map_congr rfl (congrArg Hom.toHom (assocMap_comp ..))

lemma uOver_post (L) (i : B →+* C) (f : P ⟶ (res i).obj P') (g : P' ⟶ Q') :
    uOver L i (f ≫ (res i).map g) = (g.u L).comp (uOver L i f) := by
  unfold uOver Hom.u
  rw [Tray.U.comp_map]
  exact Tray.U.map_congr rfl (congrArg Hom.toHom (assocMap_comp ..))

lemma u_level (P : PA B) (L) : (P.u L).At L := Tray.U.level _ _

abbrev uBase (P : PA B) (L) : (basic B).Hom (P.u L) :=
  Tray.U.base _ _

abbrev ux (P : PA B) (L) : P.A → (P.u L).deg0 :=
  Tray.U.x L P.boundary

lemma u_base (L) (f : P ⟶ Q) :
    (f.u L).comp (P.uBase L) = Q.uBase L :=
  Tray.U.map_base ..

lemma uOver_base (L) (i : B →+* C) (f : P ⟶ (res i).obj P') :
    (uOver L i f).comp (P.uBase L) = (P'.uBase L).comp (basicMap i) :=
  Tray.U.map_base ..

lemma u_x (L) (f : P ⟶ Q) (x : P.A) :
    (f.u L).f0 (P.ux L x) = Q.ux L (f.ring x) :=
  Tray.U.map_x ..

lemma uOver_x (L) (i : B →+* C) (f : P ⟶ (res i).obj P') (x : P.A) :
    (uOver L i f).f0 (P.ux L x) = P'.ux L (f.ring x) :=
  Tray.U.map_x ..


/-! ## Decoding UBase -/

section

variable (b : (basic B).Hom T)

/-- Extend a pre-log map to give tray data. -/
def under (g : P ⟶ residue b) : Tray.UBase P.boundary T where
  base := b
  residue := (g.liftAssoc T.res_isLog).toHom
  comm :=
    (P.boundary_ring.comp (g.liftAssoc T.res_isLog)).unique (fun _ => rfl) T.res_isLog

lemma under_toAssoc (g : P ⟶ residue b) :
    (under b g).residue.comp P.toAssoc.toHom = g.toHom :=
  congrArg Hom.toHom (toAssoc_liftAssoc ..)

end

lemma under_ext {d e : Tray.UBase P.boundary T} (hb : d.base = e.base)
    (h : d.residue.comp P.toAssoc.toHom = e.residue.comp P.toAssoc.toHom) : d = e :=
  Tray.UBase.ext hb (assoc_ext' T.res_isLog h)

def arrow (d : Tray.UBase P.boundary T) : P ⟶ residue d.base :=
  ⟨d.residue.comp P.toAssoc.toHom, RingHom.ext fun x =>
    (congrArg d.residue.ring (P.boundary_ring x).symm).trans
      (PLRing.Hom.congr_ring d.comm _)⟩

lemma arrow_under (b : (basic B).Hom T) (g : P ⟶ residue b) :
    arrow (under b g) = g :=
  hom_ext (under_toAssoc b g)

lemma under_arrow (d : Tray.UBase P.boundary T) :
    under d.base (arrow d) = d :=
  under_ext rfl (under_toAssoc ..)

lemma arrow_map (d : Tray.UBase P.boundary T) (φ : T.Hom S) :
    arrow (d.map φ) = arrow d ≫ residueMap φ rfl := rfl

/-- The canonical residue map. -/
def uResidue (P : PA B) (L : ℕ) : P ⟶ residue (P.uBase L) :=
  arrow (Tray.U.under L P.boundary)

lemma u_red_x (L) (x : P.A) :
    (P.u L).red0 (P.ux L x) = (P.uResidue L).ring x :=
  Tray.U.red_x L P.boundary x

lemma u_residue (L) (f : P ⟶ Q) :
    P.uResidue L ≫ residueMap (f.u L) (u_base L f) = f ≫ Q.uResidue L := by
  apply hom_ext
  change (f.u L).res.comp ((Tray.U.residue _ _).comp _) =
    ((Tray.U.residue _ _).comp _).comp _
  unfold Hom.u
  rw [← PLRing.Hom.comp_assoc, Tray.U.map_residue, PLRing.Hom.comp_assoc,
    PLRing.Hom.comp_assoc]
  exact congrArg _ (congrArg Hom.toHom (toAssoc_assocMap f))

lemma uOver_residue (L) (i : B →+* C) (f : P ⟶ (res i).obj P') :
    P.uResidue L ≫ residueOver i (uOver L i f) (uOver_base L i f) =
    f ≫ (res i).map (P'.uResidue L) := by
  apply hom_ext
  change (uOver L i f).res.comp ((Tray.U.residue _ _).comp _) =
    ((Tray.U.residue _ _).comp _).comp _
  rw [← PLRing.Hom.comp_assoc, uOver, Tray.U.map_residue, PLRing.Hom.comp_assoc,
    PLRing.Hom.comp_assoc]
  exact congrArg _ (congrArg Hom.toHom (toAssoc_assocMap f))

lemma pull_under {b : (basic B).Hom T} {c : (basic B).Hom S}
    (φ : T.Hom S) (hb : φ.comp b = c) (f : P ⟶ Q) (g : P ⟶ residue b) (g' : Q ⟶ residue c)
    (h : g ≫ residueMap φ hb = f ≫ g') :
    (under b g).map φ =
      (under c g').pull (.id _) f.assocMap.toHom (boundary_natural_id f) := by
  apply under_ext hb
  rw [Tray.UBase.map_residue, Tray.UBase.pull_residue, PLRing.Hom.comp_assoc,
    PLRing.Hom.comp_assoc, under_toAssoc]
  rw [show f.assocMap.toHom.comp P.toAssoc.toHom = Q.toAssoc.toHom.comp f.toHom from
    congrArg Hom.toHom (toAssoc_assocMap f), ← PLRing.Hom.comp_assoc, under_toAssoc]
  exact congrArg Hom.toHom h

lemma pull_under_over {b : (basic B).Hom T} {c : (basic C).Hom S}
    (i : B →+* C) (φ : T.Hom S) (hb : φ.comp b = c.comp (basicMap i))
    (f : P ⟶ (res i).obj P') (g : P ⟶ residue b) (g' : P' ⟶ residue c)
    (h : g ≫ residueOver i φ hb = f ≫ (res i).map g') :
    (under b g).map φ =
      (under c g').pull _ _ (boundary_over i f) := by
  apply under_ext hb
  rw [Tray.UBase.map_residue, Tray.UBase.pull_residue, PLRing.Hom.comp_assoc,
    PLRing.Hom.comp_assoc, under_toAssoc]
  rw [show f.assocMap.toHom.comp P.toAssoc.toHom = P'.toAssoc.toHom.comp f.toHom from
    congrArg Hom.toHom (toAssoc_assocMap f), ← PLRing.Hom.comp_assoc, under_toAssoc]
  exact congrArg Hom.toHom h

end PA

/-! ## Functor -/

@[implicit_reducible] def U (L : ℕ) (B : Type) [CommRing B] : PA B ⥤ Cx where
  obj P := (P.u L).cx
  map f := (f.u L).cx
  map_id P := by rw [PA.u_id]; rfl
  map_comp f g := by rw [PA.u_comp]; rfl

def UOver (L) (i : B →+* C) (f : P ⟶ (PA.res i).obj P') :
    (U L B).obj P ⟶ (U L C).obj P' :=
  (PA.uOver L i f).cx

lemma UOver_pre (L) (i : B →+* C) (f : P ⟶ Q) (g : Q ⟶ (PA.res i).obj P') :
    UOver L i (f ≫ g) = (U L B).map f ≫ UOver L i g := by
  rw [UOver, PA.uOver_pre]
  rfl

lemma UOver_post (L) (i : B →+* C) (f : P ⟶ (PA.res i).obj P') (g : P' ⟶ Q') :
    UOver L i (f ≫ (PA.res i).map g) = UOver L i f ≫ (U L C).map g := by
  rw [UOver, PA.uOver_post]
  rfl

def UMap (L) (i : B →+* C) : PA.res i ⋙ U L B ⟶ U L C where
  app P := UOver L i (𝟙 ((PA.res i).obj P))
  naturality P Q g := by
    change (U L B).map ((PA.res i).map g) ≫ UOver L i (𝟙 _) =
      UOver L i (𝟙 _) ≫ (U L C).map g
    rw [← UOver_pre, ← UOver_post, Category.comp_id, Category.id_comp]

lemma UOver_eq (L) (i : B →+* C) (f : P ⟶ (PA.res i).obj P') :
    UOver L i f = (U L B).map f ≫ (UMap L i).app P' := by
  change _ = _ ≫ UOver L i (𝟙 _)
  rw [← UOver_pre, Category.comp_id]

lemma U_isGE (L) (P : PA B) : ((U L B).obj P).IsGE 0 :=
  (P.u L).isGE_zero (P.u L).nonneg

lemma uBound {L : ℕ} (A : Tray.Frame) (h : A.At L) :
    A.cx.IsLE ((L : ℤ) - 1) := by
  intro n hn
  have z (x : A.Piece n) : x.val = 0 :=
    h.eq_zero (i := L) le_rfl (A.deg_F_of_le (by omega) x.property)
  exact ⟨fun x y => GA.Piece.ext ((z x).trans (z y).symm)⟩

lemma U_isLE (L) (P : PA B) : ((U L B).obj P).IsLE ((L : ℤ) - 1) :=
  uBound (P.u L) (P.u_level L)

/-! ## Evaluation -/

/-- Evaluate into T.plus given PA data. -/
def eval (L : ℕ) (b : (basic B).Hom T) (g : P ⟶ residue b) :
    (P.u L).Hom (T.plus L) :=
  Tray.U.eval L (PA.under b g)

lemma eval_base (L) (b : (basic B).Hom T) (g : P ⟶ residue b) :
    (eval L b g).comp (P.uBase L) = (T.plusBase L).comp b :=
  Tray.U.eval_base ..

lemma eval_residue (L) (b : (basic B).Hom T) (g : P ⟶ residue b) :
    P.uResidue L ≫ residueMap (eval L b g) (eval_base L b g) =
      g ≫ residueMap (T.plusBase L) rfl := by
  apply PA.hom_ext
  change (Tray.U.eval _ _).res.comp ((Tray.U.residue _ _).comp _) =
    (T.plusBase L).res.comp g.toHom
  rw [← PLRing.Hom.comp_assoc, Tray.U.eval_residue, PLRing.Hom.comp_assoc, PA.under_toAssoc]

lemma eval_natural {b : (basic B).Hom T} {c : (basic B).Hom S}
    (L) (φ : T.Hom S) (hb : φ.comp b = c)
    (f : P ⟶ Q) (g : P ⟶ residue b) (g' : Q ⟶ residue c)
    (h : g ≫ residueMap φ hb = f ≫ g') :
    (φ.plus le_rfl).comp (eval L b g) = (eval L c g').comp (f.u L) :=
  Tray.U.eval_naturality _ _ _ _ φ _ _ (PA.pull_under φ hb f g g' h)

lemma eval_over {b : (basic B).Hom T} {c : (basic C).Hom S}
    (L) (i : B →+* C) (φ : T.Hom S) (hb : φ.comp b = c.comp (basicMap i))
    (f : P ⟶ (PA.res i).obj P') (g : P ⟶ residue b) (g' : P' ⟶ residue c)
    (h : g ≫ residueOver i φ hb = f ≫ (PA.res i).map g') :
    (φ.plus le_rfl).comp (eval L b g) = (eval L c g').comp (PA.uOver L i f) :=
  Tray.U.eval_naturality _ _ _ _ φ _ _ (PA.pull_under_over i φ hb f g g' h)

lemma eval_pre (L) (b : (basic B).Hom T) (f : P ⟶ Q) (g : Q ⟶ residue b) :
    eval L b (f ≫ g) = (eval L b g).comp (f.u L) := by
  have r : residueMap (.id T) (b := b) (c := b) rfl = 𝟙 _ :=
    PA.hom_ext Tray.Hom.id_res
  have h := eval_natural L (.id T) (b := b) (c := b) rfl f (f ≫ g) g (by rw [r, Category.comp_id])
  rwa [Tray.Hom.plus_id, Tray.Hom.id_comp] at h

/-! ## If the boundary is given as input -/

namespace PA

section
variable {a : (basic B).res.Hom P.toPLRing}
variable (ha : P.HasBase a)

lemma HasBase.toAssoc (ha : P.HasBase a) :
    P.toAssoc.toHom.comp a = P.boundary :=
  (ha.comp P.toAssoc).unique P.boundary_ring P.assoc_isLog

/-- From the universal tray given by a pre-log ring arrow, to the
normalized version. -/
def changeBoundary (ha : P.HasBase a) (L : ℕ) :
    ((basic B).U L a).Hom (P.u L) :=
  Tray.U.map le_rfl (.id _) P.toAssoc.toHom (by rw [ha.toAssoc, Tray.Hom.id_res]; rfl)

lemma changeBoundary_iso (hp : P.log.IsLog) (L) :
    (changeBoundary ha L).IsIso :=
  Tray.U.map_isIso _ _ _ _ Tray.Hom.id_isIso (toAssoc_iso hp)

lemma changeBoundary_natural {e : (basic B).res.Hom Q.toPLRing} (he : Q.HasBase e)
    (L) (f : P ⟶ Q)
    (h : f.toHom.comp a = e.comp (Tray.Hom.id _).res) :
    (f.u L).comp (changeBoundary ha L) =
      (changeBoundary he L).comp (Tray.U.map le_rfl _ _ h) := by
  unfold Hom.u
  rw [changeBoundary, changeBoundary, Tray.U.comp_map, Tray.U.comp_map]
  exact Tray.U.map_congr rfl (congrArg Hom.toHom (toAssoc_assocMap f))

lemma changeBoundary_over {e : (basic C).res.Hom P'.toPLRing} (he : P'.HasBase e)
    (L) (i : B →+* C) (f : P ⟶ (res i).obj P')
    (h : f.toHom.comp a = e.comp (basicMap i).res) :
    (uOver L i f).comp (changeBoundary ha L) =
      (changeBoundary he L).comp (Tray.U.map le_rfl _ _ h) := by
  rw [uOver, changeBoundary, changeBoundary, Tray.U.comp_map, Tray.U.comp_map]
  exact Tray.U.map_congr rfl (congrArg Hom.toHom (toAssoc_assocMap f))

lemma eval_changeBoundary (L) (b : (basic B).Hom T)
    (g : P ⟶ residue b) (h : g.toHom.comp a = b.res) :
    (eval L b g).comp (changeBoundary ha L) = Tray.U.eval L ⟨b, g.toHom, h⟩ := by
  rw [eval, changeBoundary, Tray.U.eval_map]
  exact congrArg _ (Tray.UBase.ext rfl (under_toAssoc b g))

end

end PA
end OAI.NumberTheory.Transcendence.Deep.LDR
