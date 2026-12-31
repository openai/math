module

public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.Probe.Slab
import OAI.NumberTheory.Langlands.DG.DiagZero
public import OAI.NumberTheory.Langlands.Probe.PricingAPI
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Corepresenting line evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) {X : C} {A : E}

lemma stem_ff [F.IsEquivalence] {η : A ⟶ G.obj (F.obj X)} :
    Stem (F ⋙ G) η ↔ Stem G η := by
  have each (Y : C) :
      Function.Bijective (fun f : X ⟶ Y => η ≫ (F ⋙ G).map f) ↔
      Function.Bijective (fun g : F.obj X ⟶ F.obj Y => η ≫ G.map g) :=
    Function.Bijective.of_comp_iff (fun g : F.obj X ⟶ F.obj Y => η ≫ G.map g) ⟨F.map_injective,F.map_surjective⟩
  refine ⟨fun h Y => ?_, fun k Y => (each Y).mpr (k _)⟩
  let e := F.objObjPreimageIso Y
  have b := (each (F.objPreimage Y)).mp (h _)
  constructor
  · intro f g eq
    apply (cancel_mono e.inv).mp
    refine b.1 ?_
    dsimp only at eq ⊢
    rw [G.map_comp,G.map_comp,← Category.assoc,eq,Category.assoc]
  · intro f
    obtain ⟨g,t⟩ := b.2 (f ≫ G.map e.inv)
    dsimp only at t
    exact ⟨g ≫ e.hom,by dsimp only; rw [G.map_comp,← Category.assoc,t,Category.assoc,
      ← G.map_comp,Iso.inv_hom_id,G.map_id,Category.comp_id]⟩

lemma stem_lift [F.IsEquivalence] {Y : D} {η : A ⟶ G.obj Y} (h : Stem G η) :
    ∃ (X : C) (a : A ⟶ (F ⋙ G).obj X), Stem (F ⋙ G) a :=

  ⟨F.objPreimage Y,η ≫ G.map (F.objObjPreimageIso Y).inv,
    (stem_ff F G).mpr (h.of_iso (.refl _) (F.objObjPreimageIso Y).symm (by simp))⟩

end

set_option backward.isDefEq.lazyProjDelta false

universe u

variable {T : DGCat.{u}} [Stable T] [VertexLaw.{u}]

section

variable {B : Type} [Category.{0} B] [Preadditive B] [Linear ℚ B]

abbrev thorn (x : B) := (vert (K := (lin B).bar) T x).h
set_option backward.isDefEq.respectTransparency false in

lemma thorn_stem (p : lin.Proper B)
    {x : B} {X : Enh (lin B) T} {A} {η : A ⟶ X.ob x}
    (one : Function.Bijective (fun q : ℚ => q • 𝟙 x))
    (o : Stem (thorn x) η) (y : B) {I : Type} (b : Module.Basis I ℚ (x ⟶ y)) :
    IsIso η ∧ Petals (fun i => η ≫ X.h.map ((lin.ι B).map (b i))) := by
  obtain ⟨L,a,h⟩ := VertexLaw.exists_free p x A
  obtain ⟨e,k⟩ := Stem.unique (F := thorn x) (VertexLaw.bijective p h) o
  have v : Petals (fun i => a ≫ L.h.map ((lin.ι B).map (b i))) := by
    intro Z
    simpa only [Category.assoc] using! h y b Z
  constructor
  · rw [← k]
    have := h.isIso_of one
    infer_instance
  refine v.of_iso (𝟙 A) ((thorn y).map e.hom) ?_
  intro i
  rw [Category.id_comp, ← k,Category.assoc,Category.assoc]
  exact congrArg (a ≫ ·) (atV_nat e.hom _)

end

open SubLine

variable {ι : Type} [Finite ι] [BoxAPI.{u}] {d : ι → ℕ} {x y : ι → ℤ}

lemma seed (x : ι → ℤ) (A : T.Obj) :
    ∃ (X : (Probe.cat ℤ d T).Obj) (η : A ⟶ cell X x), Orchid η := by
  let i := mk d x (box_first d x)
  have := BoxAPI.equivalence d x T
  have eq : (restrict d (box d x) T).h ⋙ thorn i = see x := by
    erw [thorn,restrict,← Strict.comp_h,Shape.Hom.vert_pull]
    rfl
  change ∃ X, ∃ η, Stem (see x) (X := X) (A := A) η
  rw [← eq]
  obtain ⟨Y,η,h⟩ := VertexLaw.exists_free (proper d _) i A
  exact stem_lift _ _ (VertexLaw.bijective (proper d _) h)

omit [VertexLaw] in
lemma to_tail {a} (hx : x ∈ box d a) {X : (Probe.cat ℤ d T).Obj} {A}
    {η : A ⟶ cell X x} (o : Orchid η) :
    Stem (thorn (mk d x (show x ∈ Set.Ici a from fun i => (hx i).1)))
      (X := (restrict d (Set.Ici a) T).obj X) η := by
  have sub : box d a ⊆ Set.Ici a := fun _ hy i => (hy i).1
  let i := mk d x hx
  let F := ((trim d sub T).comp (restrict d _ T))
  have : F.h.IsEquivalence := by unfold F; rw [trim_restrict]; exact BoxAPI.equivalence ..

  have h : Stem (thorn i) (X := F.obj X) η := by
    apply (stem_ff F.h (thorn i)).mp
    intro Y
    have e (f : X ⟶ Y) : (F.h ⋙ thorn i).map f = (see x).map f := by
      change atV (F.h.map f) i = _
      unfold F trim restrict
      erw [Strict.comp_h_map,atV_pull,atV_pull]
      rfl
    exact (show (fun f => η ≫ (F.h ⋙ thorn i).map f) = (fun f : X ⟶ Y => η ≫ (see x).map f)
      from funext fun f => congrArg (η ≫ ·) (e f)) ▸ (o Y)
  intro Y
  have v := (h ((trim d sub T).obj Y)).comp (BoxAPI.lan a .rfl sub .rfl X Y)
  refine congrArg Function.Bijective ?_ |>.mp v
  exact funext fun f => congrArg (η ≫ ·) (atV_pull (widenMap d sub) f i)

lemma sprout {X : (Probe.cat ℤ d T).Obj} {A} {η : A ⟶ cell X x}
    (o : Orchid η) (le : ∀ i, x i ≤ y i + d i) :
    IsIso η ∧ Petals (fun m : Monom d x y => η ≫ bud X m) := by
  let a := fun i => x i - (d i : ℤ)
  have hx : x ∈ box d a := by intro i; dsimp only [a]; omega
  let l := mk d x (show x ∈ Set.Ici a from fun i => (hx i).1)
  let r := mk d y (show y ∈ Set.Ici a from fun i => sub_le_iff_le_add.mpr (le i))
  obtain ⟨e,k⟩ := thorn_stem (proper d _) (SubLine.one l) (to_tail hx o) r (basis l r)
  refine ⟨e, congrArg Petals ?_ |>.mp k⟩
  refine funext fun m => congrArg (η ≫ ·) ?_
  change (SubLine.lines ((restrict d _ T).obj X)).map (basis l r m) = bud X m
  refine eq_of_heq (show _ ≍ bud X m from ?_)
  rw [lines_restrict,basis_apply]
  rfl

omit [VertexLaw] in
lemma sees (a) (X : (Probe.cat ℤ d T).Obj)
    (z : ∀ x ∈ box d a, Limits.IsZero (cell X x)) : Limits.IsZero X := by
  have := BoxAPI.equivalence d a T
  have t : Limits.IsZero ((restrict d (box d a) T).h.obj X) :=
    Diag.isZero_of_ob (fun i => z (Line.level (FullDom.val i)) i.ok)
  exact (Limits.IsZero.iff_id_eq_zero _).mpr
    ((restrict d (box d a) T).h.map_injective (t.eq_of_src _ _))

lemma orchidAPI : OrchidAPI.{u} where
  garden d T _ := {
    some := seed
    iso := fun {x} _ _ _ o => (sprout (y := x) o (by simp)).1
    petals o le := (sprout o le).2
    detects := sees }

end OAI.NumberTheory.Langlands.Probe

/-!
# Pointwise cuts in boxes
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits DG
open scoped ZeroObject

variable {ι : Type} [Finite ι] {d : ι → ℕ} {T : DGCat.{0}} [Stable T]
    [OrchidAPI.{0}] (P : Cuts T.triCat) {p : ℝ}
    {X Y : (cat ℤ d T).triCat} {a : ι → ℤ}

set_option backward.isDefEq.lazyProjDelta false

lemma Orchid.box_high {x} (hx : x ∈ box d a) {A} {η : A ⟶ cell X x}
    (o : Orchid η) (h : P.High p A) :
    ∀ y ∈ box d a, P.High p (cell X y) :=
  fun _ hy => (o.copies (in_bounds hx hy)).build_of_ext (P := P.High p)
    (P.high_zero _ (isZero_zero _)) (fun t => P.high_ext t) h

lemma box_orth (high : ∀ x ∈ box d a, P.High p (cell X x))
    (low : ∀ x ∈ box d a, P.Low p (cell Y x)) : ∀ f : X ⟶ Y, f = 0 := by
  refine box_peel a (fun X => (∀ x ∈ box d a, P.High p (cell X x)) → ∀ f : X ⟶ Y, f = 0) (fun _ z _ _ => z.eq_of_src _ _) ?_ X high
  intro X x hx L η o Z t ih high
  have hL := o.box_high P hx (high x hx)
  refine t.left (fun i => ?_) (ih (fun y hy =>
    P.high_right (t.map (sees_exact y)) (high y hy) (hL y hy) (by linarith)))
  exact (o Y).1 ((P.orth (high x hx) (low x hx) _).trans (P.orth (high x hx) (low x hx) _).symm)

lemma box_cut (a) (p) (X : (cat ℤ d T).triCat) :
    ∃ H L, (∀ x ∈ box d a, P.High p (cell H x)) ∧
      (∀ x ∈ box d a, P.Low p (cell L x)) ∧ (cat ℤ d T).triCat.ext H X L := by
  revert X
  refine box_sweep a (fun x Y => P.Low p (cell Y x)) _ (fun X h =>
    ⟨0,X,fun y _ => P.high_zero _ ((sees_exact y).isZero (isZero_zero _)),h,
      ((cat ℤ d T).triCat.id₂ _).ext⟩) ?_
  intro X x hx
  obtain ⟨A,B,h,l,f,g,t⟩ := P.exists_cut p (cell X x)
  obtain ⟨L,η,o⟩ := (garden d T).some x A
  have v := o.iso
  obtain ⟨u,e⟩ := (o X).2 f
  obtain ⟨Z,_,s⟩ := (cat ℤ d T).triCat.cone u
  refine ⟨Z,?_,fun y hy n w => ?_,?_⟩
  · apply P.low_iso l
    exact ((t.of_iso (g' := g) (asIso η) (.refl _) (.refl _) (by simpa using e.symm)
      (by simp)).cone_iso (sees_exact x s)).choose
  · exact P.low_iso w ((sees_exact y s).ext.iso₂ (o.zero (in_bounds hx hy) n)).some
  · rintro ⟨H,M,hi,lo,c⟩
    obtain ⟨K,b,k⟩ := s.ext.assoc' c
    exact ⟨K,M,fun y hy => P.high_ext (k.map (sees_exact y)) (o.box_high P hx h y hy) (hi y hy),lo,b⟩

lemma boxed (d : ι → ℕ) (T : DGCat.{0}) [Stable T] :
    Boxed d (tests ℤ d T) where
  exact := sees_exact
  cuts a P := ⟨{
    High p X := ∀ x ∈ box d a, P.High p (cell X x)
    Low p X := ∀ x ∈ box d a, P.Low p (cell X x)
    high_iso h e x hx := P.high_iso (h x hx) ((see x).mapIso e)
    low_iso h e x hx := P.low_iso (h x hx) ((see x).mapIso e)
    high_mono h le x hx := P.high_mono (h x hx) le
    low_mono h le x hx := P.low_mono (h x hx) le
    high_susp s := forall₂_congr fun x _ => P.high_susp (s.map (sees_exact x))
    low_susp s := forall₂_congr fun x _ => P.low_susp (s.map (sees_exact x))
    orth h l := box_orth P h l
    exists_cut := box_cut P a
    bounded X := by
      choose b c h l using fun x => P.bounded (cell X x)
      obtain ⟨p,v⟩ := ((finite_box d a).image b).bddBelow
      obtain ⟨q,w⟩ := ((finite_box d a).image c).bddAbove
      exact ⟨p,q,fun x hx => P.high_mono (h x) (v ⟨x,hx,rfl⟩),
        fun x hx => P.low_mono (l x) (w ⟨x,hx,rfl⟩)⟩ },fun _ _ => .rfl,fun _ _ => .rfl⟩

lemma boxedAPI : BoxedAPI where boxed := boxed

end OAI.NumberTheory.Langlands.Probe
