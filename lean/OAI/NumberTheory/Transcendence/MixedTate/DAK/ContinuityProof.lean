module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Continuity
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Field
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Cancellation

/-! Compatibility and continuity under field extension. -/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory Stable Box Raw _root_.OAI.NumberTheory.Transcendence.MixedTate.DAK.System Trace DAgm

namespace Over

variable {k l : Type} [Field k] [Field l] (u : k →+* l)

abbrev bc := baseChange (Sp.map u)
abbrev b := SmFT.baseChangeFunctor (Sp.map u)
abbrev compare := SmFT.baseChangeBaseIso (Sp.map u)

def ring (X : SmFT k) : Reg X ⟶ Reg ((b u).obj X) :=
  (X.cart (Sp.map u)).hom.appTop

lemma ring_nat {X Y} (f : X ⟶ Y) :
    sections f ≫ ring u X = ring u Y ≫ sections ((b u).map f) :=
  congrArg Scheme.Hom.appTop (SFT.baseChange_cart f.base (Sp.map u)).symm

lemma ring_compare :
    ring u (SmFT.base k) ≫ sections (compare u).inv ≫ (baseIso l).hom =
      (baseIso k).hom ≫ CommRingCat.ofHom u := by
  have e : ring u (SmFT.base k) ≫ sections (compare u).inv = (Sp.map u).appTop :=
    congrArg Scheme.Hom.appTop
      (((SmFT.base k).cart (Sp.map u)).iso_inv (SFT.Cart.base (Sp.map u)))
  rw [← Category.assoc,e]
  exact Scheme.ΓSpecIso_naturality _

variable (M : RingKModel) (S : System k) (U : System l)

def push : Theory k M ⟶ (b u).op ⋙ Theory l M where
  app X := M.K.map (ring u X.unop)
  naturality _ _ f :=
    (M.K.map_comp ..).symm.trans ((congrArg M.K.map (ring_nat u f.unop)).trans (M.K.map_comp ..))

abbrev send {A} : Raw A (Theory k M) →+ Raw (A.map (b u)) (Theory l M) :=
  Raw.send _ (push u M)

lemma run_send {j i} (h : j+i=0) {X} (x : Raw (Slice X j) (Theory k M)) :
    Slice.run h (restrict (b u) (send u M x)) = (M.K.map (ring u X)).H _ (Slice.run h x) := by
  rw [send,restrict_send, Slice.run_post]; rfl

def along {X : SmFT k} {Y} (f : (b u).obj X ⟶ Y) (j) :
    (Slice X j).map (b u) ⟶ Slice Y j :=
  (Slice.along (b u) X j).hom ≫ Slice.map f j

lemma run_along {j i} (h : j+i=0) {X : SmFT k} {Y} (f : (b u).obj X ⟶ Y)
    (y : Raw (Slice Y j) (Theory l M)) :
    Slice.run h (restrict (b u) (pre (along u f j) y)) =
      (M.K.map (sections f)).H _ (Slice.run h y) :=
  Slice.run_restrict h _ (((Slice.along_spot ..).comp (Slice.spot f j)).congr
    (ZArrow.id_comp _)) y

def point (j) : (pt k j).map (b u) ≅ pt l j :=
  Slice.along (b u) (SmFT.base k) j ≪≫
    { hom := Slice.map (compare u).hom j
      inv := Slice.map (compare u).inv j
      hom_inv_id := by rw [← Slice.map_comp,Iso.hom_inv_id,Slice.map_id]; rfl
      inv_hom_id := by rw [← Slice.map_comp,Iso.inv_hom_id,Slice.map_id] }

lemma point_send (j) (x : Raw (pt k j) (Theory k M)) :
    (M.map u).H _ (S.result M j (S.pass M _ x)) =
      U.result M j (U.act M ((Q l).map (point u j).inv) (U.pass M _ (send u M x))) := by
  let y := pre (point u j).inv (send u M x)
  have e : pre (along u (compare u).hom j) y = send u M x := by
    change pre (point u j).hom (pre _ _) = _
    rw [← pre_comp,Iso.hom_inv_id,Raw.pre_id]
  have w := run_along u M (add_neg_cancel _) (compare u).hom y
  rw [e,run_send] at w
  have t : sections (compare u).hom ≫ sections (compare u).inv = 𝟙 _ :=
    congrArg sections (compare u).inv_hom_id
  rw [result_pass,act_pass,result_pass]
  change (M.K.map (CommRingCat.ofHom u)).H _ _ = _
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← Functor.map_comp, ← ring_compare,
    Functor.map_comp,Cx.comp_H,AddMonoidHom.comp_apply,w,
    ← AddMonoidHom.comp_apply, ← Cx.comp_H, ← Functor.map_comp,
    ← Category.assoc,t,Category.id_comp]

lemma box_send (n) :
    ∃ g : (J k n).map (b u) ⟶ J l n,
      send u M (θ M k n) = pre g (θ M l n) := by
  obtain ⟨f,e⟩ := ((Box.rep l n).bij ((b u).obj (box k n))).2
    (Units.map (ring u _).hom.toMonoidHom ∘ tuple k n)
  use along u f n
  apply (restrict _).injective
  apply (Slice.run (add_neg_cancel _)).injective
  rw [run_send,run_along,Trace.run,Trace.run]
  erw [Cx.Hom.H_cl (M.K.map (ring u _)) (Trace.cycle M (tuple k n)),
    Cx.Hom.H_cl (M.K.map (sections f)) (Trace.cycle M (tuple l n)),map_value,map_value]
  exact congrArg (fun z => (M.K.obj _).cl (value M z)) e.symm

def τ (A) (x : Raw A (Theory k M)) : U.Group M (A.map (b u)) :=
  U.pass M _ (send u M x)

lemma τ_nat {A B} (g : A ⟶ B) (x) :
    U.act M ((bc u).map ((Q k).map g)) (τ u M U B x) = τ u M U A (pre g x) := by
  rw [τ,τ,send,send,send_pre,← act_pass,baseChange_Q_map]

lemma τ_seed (n) :
    ∃ c, τ u M U _ (seed k M n) = U.inc M _ n c := by
  obtain ⟨g,e⟩ := box_send u M n
  rw [τ,seed,send,send_pre,← send,e,← pre_comp,← U.inc_via_box]
  exact ⟨_,rfl⟩

local notation "src" j:max => Functor.obj (bc u) (Functor.obj (Q k) (pt k j))
local notation "tgt" n:max => Functor.obj (bc u) (Functor.obj (Q k) (Tpow k n))

def pIso (j) : src j ≅ (Q l).obj (pt l j) := (Q l).mapIso (point u j)

lemma compatible (j n) :
    ∃ c : tgt n ⟶ (Q l).obj (Tpow l n),
      ∀ f, (M.map u).H _ (S.symbol M j n f) =
        U.symbol M j n ((pIso u j).inv ≫ (bc u).map f ≫ c) := by
  obtain ⟨c,hc⟩ := τ_seed u M U n
  refine ⟨c, fun f => ?_⟩
  obtain ⟨x,hx⟩ := (S.k_iso M (pt_affine k j) 0).2 (S.inc M _ n f)
  change S.pass M _ x = _ at hx
  change (M.map u).H _ (S.result M _ (S.inc M _ n f)) = U.result M _ (U.inc M _ n _)
  rw [← hx,point_send u M S U, ← τ]
  erw [S.transform (A := pt k j) M U (bc u) (τ u M U) (fun g => τ_nat u M U g) f x (seed k M n) hx,
    hc,← U.inc_comp, ← U.inc_comp]
  rfl

def Scalar {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C] (X : C) :=
  Function.Surjective (fun r : ℚ => r • 𝟙 X)

section
variable {C D : Type*} [Category* C] [Preadditive C] [Linear ℚ C]
  [Category* D] [Preadditive D] [Linear ℚ D]
  {F : C ⥤ D} [F.Additive] {X Y : C} {A B : D}

lemma Scalar.map (s : Scalar X) (h : Function.Surjective (F.map (X := X) (Y := X))) :
    Scalar (F.obj X) := by
  intro f
  obtain ⟨x,rfl⟩ := h f
  obtain ⟨r,rfl⟩ := s x
  exact ⟨r,by simp⟩

lemma absorb (s : Scalar A) (t : Scalar B) (a : F.obj X ≅ A) (b : F.obj Y ≅ B)
    (p : A ⟶ F.obj X) (r : F.obj Y ⟶ B) (f : X ⟶ Y) :
    ∃ g, p ≫ F.map f ≫ r = a.inv ≫ F.map g ≫ b.hom := by
  obtain ⟨c,hc⟩ := s (p ≫ a.hom)
  obtain ⟨d,hd⟩ := t (b.inv ≫ r)
  dsimp only at hc hd
  have e : p = c • a.inv := by rw [← cancel_mono a.hom,Linear.smul_comp,a.inv_hom_id,hc]
  have e' : r = d • b.hom := by rw [← cancel_epi b.inv,Linear.comp_smul,b.inv_hom_id,hd]
  exact ⟨c • d • f, by simp [e,e', smul_comm d c]⟩

end

lemma pt_scalar [FieldFacts] [CharZero k] (j) : Scalar ((Q k).obj (pt k j)) :=
  Scalar.map (F := shiftFunctor _ j) (FieldFacts.unit k).2
    (Functor.map_surjective _)

lemma T_scalar [FieldFacts] [TwistCancel] [CharZero k] (n) :
    Scalar ((Q k).obj (Tpow k n)) := by
  induction n with
  | zero => exact (FieldFacts.unit k).2
  | succ n ih =>
    exact ih.map (F := tensorLeft ((Q k).obj (T k)))
      (TwistCancel.cancel (allAffine_Tpow k n) n).2

def into (j n) (c : tgt n ⟶ (Q l).obj (Tpow l n)) :
    TGroup k j n →+ TGroup l j n :=
  AddMonoidHom.mk' (fun f => (pIso u j).inv ≫ (bc u).map f ≫ c) (by simp)

include M S U in
theorem lift [FieldFacts] [TwistCancel] [CharZero k] [CharZero l]
    (w : UnitsQiso) (j n)
    (a : src j ≅ (Q l).obj (pt l j))
    (b : tgt n ≅ (Q l).obj (Tpow l n))
    (x : TGroup l j n) (y)
    (h : (M.map u).H _ y = U.symbol M j n x) :
    ∃ z : TGroup k j n, x = a.inv ≫ (bc u).map z ≫ b.hom := by
  have m := S.symbol_splitting M w j
  have m' := U.symbol_splitting M w j
  choose c e using compatible u M S U j
  have z := m.proj_map m' (r := fun n => n) Function.injective_id
    (fun t => into u j t (c t)) ((M.map u).H _) e n y
  rw [h,m'.proj_self] at z
  obtain ⟨g,hg⟩ := absorb (pt_scalar j) (T_scalar n) a b
    (pIso u j).inv (c n) (m.proj n y)
  exact ⟨g,z.trans hg⟩

end Over

theorem assemblyStepContinuity :
    HasSystems → HasRingKModel → UnitsQiso → FieldFacts → TwistCancel → Continuity := by
  rintro _ ⟨M⟩ w _ _
  constructor
  intro k _ _ I _ L _ u dir cover j n x
  obtain ⟨U⟩ := HasSystems.ne k
  let F (i) := (u i).fieldRange
  have d : Directed (· ≤ ·) F := dir
  have c : ⨆ i, F i = ⊤ := by
    refine top_unique fun z _ => ?_
    obtain ⟨i,h⟩ := cover z
    exact (le_iSup F i) h
  obtain ⟨i,y,hy⟩ := M.field_union F d c (U.symbol M j n x)
  let f : L i →+* F i := (u i).rangeRestrictField
  have bij : Function.Bijective f := ⟨f.injective,(u i).rangeRestrict_surjective⟩
  obtain ⟨y,rfl⟩ := (Plus.map_qiso M f bij (-j)).2 y
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← M.map_comp] at hy
  have : CharZero (L i) := (u i).charZero
  obtain ⟨S⟩ := HasSystems.ne (L i)
  exact ⟨i,fun a b => Over.lift (u i) M S U w j n a b x y hy⟩

end OAI.NumberTheory.Transcendence.MixedTate.DAK
