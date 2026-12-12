module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ConstructionMoves
public import Mathlib.CategoryTheory.Widesubcategory
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Quillen

/-!
# Relative moves and resolution

Use the criterion via moves for an exact subcategory (we impose a
slightly stronger closure property). Use either admissible monos with
cokernel in the subcategory, or admissible epis with kernel in it.
We show the categories of strings are exact. The pieces required
to certify the relative computation come from evaluating at the
first (resp. last) vertex, and taking the cokernel (resp. kernel) of
the comparison to the constant string there.

Used for resolution (epi), dévissage (mono), localization (mono).
For dévissage it matters that the moves need not be closed under
composition.

We finish by proving resolution: on flags, the one-step resolution
hypothesis still holds, and this implies that paths for the epi moves
are contractible in the homological sense (Quillen's theorem A and a
pullback contraction).
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open PCat

/-! ## Closure property -/

section
variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]

def Side (P : ObjectProperty C) (X : C) : Prop :=
  (∃ (A B : C) (i : X ⟶ A) (p : A ⟶ B), SES i p ∧ P A ∧ P B) ∨
  (∃ (A B : C) (i : A ⟶ B) (p : B ⟶ X), SES i p ∧ P A ∧ P B)

structure ClosedPair (P : ObjectProperty C) : Prop extends ClosedSums P where
  fill {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z} :
    SES u v → P X → P Z → Side P Y → P Y

namespace ClosedPair

variable {P : ObjectProperty C}

lemma of_ext (p : ClosedExt P) : ClosedPair P where
  toClosedSums := p.sums
  fill s x z _ := p.middle s x z

lemma of_sq (p : ClosedSQ P) : ClosedPair P where
  toClosedSums := p.toClosedSums
  fill _ _ _ := by
    rintro (⟨_,_,_,_,s,a,_⟩ | ⟨_,_,_,_,s,_,b⟩)
    · exact p.sub s.inj a
    · exact p.quot s.surj b

lemma exact [IsExact C] (p : ClosedPair P) : IsExact P.FullSubcategory where
  zero := p.hasZero
  biprods := p.hasBiprod
  comp_mono := by
    rintro X _ Z _ _ ⟨A, _, s⟩ ⟨B, _, t⟩
    obtain ⟨_,_,u⟩ := s.base.adMono.comp t.base.adMono
    obtain ⟨_,_,_,_,v⟩ := s.base.cok_comp t.base u
    exact .by_full u (p.fill v A.property B.property (.inr ⟨_,_,_,_,u,X.property,Z.property⟩))
  comp_epi := by
    rintro X _ Z _ _ ⟨A, _, s⟩ ⟨B, _, t⟩
    obtain ⟨_,_,u⟩ := s.base.adEpi.comp t.base.adEpi
    obtain ⟨_,_,_,_,v⟩ := s.base.ker_comp t.base u
    exact .by_full u (p.fill v A.property B.property (.inl ⟨_,_,_,_,u,X.property,Z.property⟩))

lemma tests {D : Type} [SmallCategory D] [Preadditive D] [Probes D] {S : ObjectProperty D}
    (p : ClosedPair S)
    (detect : ∀ x, (∀ F : C ⥤ D, IsExactFn F →
      (∀ y, P y → S (F.obj y)) → S (F.obj x)) → P x) :
    ClosedPair P where
  zero h := detect _ fun _ e _ => p.zero (e.map_zero h)
  sum b x y := detect _ fun F e f => by
    have := e.add
    exact p.sum (b.push F) (f _ x) (f _ y)
  fill s x z t := detect _ fun _ e f => p.fill (e.map s) (f _ x) (f _ z) (by
    rcases t with ⟨_,_,_,_,u,a,b⟩ | ⟨_,_,_,_,u,a,b⟩
    · exact .inl ⟨_,_,_,_,e.map u,f _ a,f _ b⟩
    · exact .inr ⟨_,_,_,_,e.map u,f _ a,f _ b⟩)

lemma inside {Q : ObjectProperty C} (p : ClosedExt P) (l : Q ≤ P)
    (q : ClosedPair (fun x : P.FullSubcategory => Q x.obj)) : ClosedPair Q where
  zero {X} h := q.zero (X := ⟨X, p.zero h⟩) (zero_full_iff.mpr h)
  sum b x y := q.sum (X := ⟨_,l _ x⟩) (Y := ⟨_,l _ y⟩)
    (Z := ⟨_,p.sums.sum b (l _ x) (l _ y)⟩) (.pull P.ι b) x y
  fill s x z t := by
    refine q.fill (X := ⟨_,l _ x⟩) (Z := ⟨_,l _ z⟩)
      (Y := ⟨_,p.middle s (l _ x) (l _ z)⟩) (u := ⟨_⟩) (v := ⟨_⟩)
      ((ses_full_iff ..).mpr s) x z ?_
    rcases t with ⟨_,_,i,j,u,a,b⟩ | ⟨_,_,i,j,u,a,b⟩
    · exact .inl ⟨⟨_,l _ a⟩,⟨_,l _ b⟩,⟨i⟩,⟨j⟩, (ses_full_iff ..).mpr u,a,b⟩
    · exact .inr ⟨⟨_,l _ a⟩,⟨_,l _ b⟩,⟨i⟩,⟨j⟩, (ses_full_iff ..).mpr u,a,b⟩

end ClosedPair

/-! ## The moves -/

variable {X Y Z : C}

def Up (P : ObjectProperty C) (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (g : Y ⟶ Z), SES f g ∧ P Z

def Down (P : ObjectProperty C) (g : X ⟶ Y) : Prop :=
  ∃ (Z : C) (f : Z ⟶ X), SES f g ∧ P Z

variable {P : ObjectProperty C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Up.mono (h : Up P f) : AdMono f := let ⟨_,_,s,_⟩ := h; s.adMono
lemma Down.epi (h : Down P g) : AdEpi g := let ⟨_,_,s,_⟩ := h; s.adEpi

lemma Up.comp [IsExact C] (pf : Up P f) (pg : Up P g) (p : ClosedExt P) :
    Up P (f ≫ g) := by
  obtain ⟨_,_,s,a⟩ := pf
  obtain ⟨_,_,t,b⟩ := pg
  obtain ⟨_,_,u⟩ := s.adMono.comp t.adMono
  obtain ⟨_,_,_,_,v⟩ := s.cok_comp t u
  exact ⟨_,_,u,p.middle v a b⟩

lemma Down.comp [IsExact C] (pf : Down P f) (pg : Down P g) (p : ClosedExt P) :
    Down P (f ≫ g) := by
  obtain ⟨_,_,s,a⟩ := pf
  obtain ⟨_,_,t,b⟩ := pg
  obtain ⟨_,_,u⟩ := s.adEpi.comp t.adEpi
  obtain ⟨_,_,_,_,v⟩ := s.ker_comp t u
  exact ⟨_,_,u,p.middle v a b⟩

variable [HasZeroObject C]

lemma Up.cok (h : Up P f) (p : ClosedSums P) (t : SES f g) : P Z := by
  obtain ⟨_,_,s,a⟩ := h
  obtain ⟨e,_⟩ := s.alignRight t (a := 𝟙 _) (b := 𝟙 _) (by simp)
  exact p.iso e a

lemma Down.ker (h : Down P g) (p : ClosedSums P) (t : SES f g) : P X := by
  obtain ⟨_,_,s,a⟩ := h
  obtain ⟨e,_⟩ := s.alignLeft t (b := 𝟙 _) (c := 𝟙 _) (by simp)
  exact p.iso e a

def rising (p : ClosedPair P) : Moves C where
  ok _ _ := Up P
  iso f _ := ⟨_,_, SES.of_zero_right (isZero_zero C) f 0, p.zero (isZero_zero _)⟩
  post h g _ := let ⟨_,_,s,a⟩ := h; ⟨_,_,s.mid g,a⟩

def falling (p : ClosedPair P) : Moves C where
  ok _ _ := Down P
  iso f _ := ⟨_,_, SES.of_zero_left (isZero_zero C) 0 f, p.zero (isZero_zero _)⟩
  post h g _ := let ⟨_,_,s,a⟩ := h; ⟨_,_,s.post g,a⟩

variable (C)

def monos : Moves C where
  ok _ _ := AdMono
  iso f _ := .of_iso f
  post h g _ := let ⟨_,_,s⟩ := h; (s.mid g).adMono

def epis : Moves C where
  ok _ _ := AdEpi
  iso f _ := .of_iso f
  post h g _ := let ⟨_,_,s⟩ := h; (s.post g).adEpi

end

namespace Relative

variable {a : SimplexCategory} {C : PCat}

def evalMap (M : Moves C) {i j : V a} (f : i ⟶ j) :
    (M.atVertex i).F ⟶ (M.atVertex j).F where
  app X := X.obj.map f
  naturality _ _ u := (u.hom.naturality _).symm

variable [IsExact C]

lemma closed_monos : ClosedExt ((monos C).property a) where
  zero h i _ _ := AdMono.of_isZero ((IsExactFn.eval i).map_zero h) _
  middle {_ _ _ u v} s l r i j f :=
    (s.app i).adMonoMid (s.app j) (u.naturality f).symm (v.naturality f).symm
      (l f) (r f)

lemma closed_epis : ClosedExt ((epis C).property a) where
  zero h _ j _ := AdEpi.of_isZero ((IsExactFn.eval j).map_zero h) _
  middle {_ _ _ u v} s l r i j f :=
    (s.app i).adEpiMid (s.app j) (u.naturality f).symm (v.naturality f).symm
      (l f) (r f)

open scoped ZeroObject

lemma contract_monos : (monos C).ContractibleFlags :=
  fun _ => Moves.contracts 0 fun _ =>
    Moves.slide _ _ 0 (fun _ _ _ _ t =>
      AdMono.of_isZero ((Flags.eval t).exact.map_zero (isZero_zero _)) _) _

lemma contract_epis : (epis C).ContractibleFlags :=
  fun _ => Moves.contracts 0 fun _ =>
    (Moves.slide _ _ 0 (fun _ _ _ _ t =>
      AdEpi.of_isZero ((Flags.eval t).exact.map_zero (isZero_zero _)) _) _).symm

variable {P : ObjectProperty C}

lemma closed_rising (p : ClosedPair P) :
    ClosedPair ((rising p).property a) := by
  refine ClosedPair.inside (closed_monos (C := C)) (fun _ h _ _ f => Up.mono (h f)) ?_
  apply ClosedPair.tests p
  intro X h i j f
  have m : AdMono (evalMap (monos C) f) :=
    (adMono_app_iff _).mpr fun Y => Y.property f
  obtain ⟨F,_,s⟩ := m
  refine ⟨_,_,s.app X,h F (s.exactRight ((monos C).atVertex _).exact
    ((monos C).atVertex _).exact) ?_⟩
  exact fun Y y => Up.cok (y f) p.toClosedSums (s.app Y)

lemma closed_falling (p : ClosedPair P) :
    ClosedPair ((falling p).property a) := by
  refine ClosedPair.inside (closed_epis (C := C)) (fun _ h _ _ f => Down.epi (h f)) ?_
  apply ClosedPair.tests p
  intro X h i j f
  have m : AdEpi (evalMap (epis C) f) :=
    (adEpi_app_iff _).mpr fun Y => Y.property f
  obtain ⟨F,_,s⟩ := m
  refine ⟨_,_,s.app X,h F (s.exactLeft ((epis C).atVertex _).exact
    ((epis C).atVertex _).exact) ?_⟩
  exact fun Y y => Down.ker (y f) p.toClosedSums (s.app Y)

omit [IsExact C] in
lemma up_desc {X Y Z B D : C} {i : X ⟶ Y} {f : Y ⟶ Z}
    {q : Y ⟶ B} {r : Z ⟶ D} {b : B ⟶ D}
    (h : Up P f) (s : SES i q) (t : SES (i ≫ f) r)
    (w : f ≫ r = q ≫ b) : Up P b := by
  obtain ⟨_,_,u,p⟩ := h
  obtain ⟨v,_,e,_,m⟩ := s.cok_comp u t
  have : v = b := s.surj.cancel.mp (e.trans w)
  exact this ▸ ⟨_,_,m,p⟩

omit [IsExact C] in
lemma down_lift {X Y Z B D : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {i : B ⟶ X} {j : D ⟶ Y} {b : B ⟶ D}
    (h : Down P f) (s : SES i (f ≫ g)) (t : SES j g)
    (w : b ≫ j = i ≫ f) : Down P b := by
  obtain ⟨_,_,u,p⟩ := h
  obtain ⟨_,v,_,e,m⟩ := u.ker_comp t s
  have : v = b := t.inj.cancel.mp (e.trans w.symm)
  exact this ▸ ⟨_,_,m,p⟩

lemma first_adMono (p : ClosedPair P) :
    AdMono ((rising p).fromFirst (a := a)) := by
  refine (adMono_app_iff _).mpr fun X => ?_
  have m : AdMono (((rising p).fromFirst.app X).hom) :=
    (adMono_app_iff _).mpr fun _ => Up.mono (X.property _)
  obtain ⟨Z,q,s⟩ := m
  refine AdMono.by_full s fun i j f =>
    up_desc (X.property f) (s.app i) ?_ (q.naturality f)
  change SES (X.obj.map _ ≫ X.obj.map f) _
  rw [← X.obj.map_comp]
  exact s.app j

lemma last_adEpi (p : ClosedPair P) :
    AdEpi ((falling p).toLast (a := a)) := by
  refine (adEpi_app_iff _).mpr fun X => ?_
  have m : AdEpi (((falling p).toLast.app X).hom) :=
    (adEpi_app_iff _).mpr fun _ => Down.epi (X.property _)
  obtain ⟨Z,q,s⟩ := m
  refine AdEpi.by_full s fun i j f =>
    down_lift (X.property f) ?_ (s.app j) (q.naturality f)
  change SES _ (X.obj.map f ≫ X.obj.map _)
  rw [← X.obj.map_comp]
  exact s.app i

open Moves

omit [IsExact C] in
lemma pieces_range {L : Moves (PCat.sub P)} {M : Moves C}
    (m : L.Maps M P.ι)
    (refl : ∀ ⦃X Y : P.FullSubcategory⦄ (f : X ⟶ Y), M.ok f.hom → L.ok f)
    (q : M.strings a ⟶ M.strings a)
    (h : ∀ X i, P ((q ≫ M.atVertex i).F.obj X)) :
    ∀ {g f}, Pieces g f q → ∃ w, Pieces g f (w ≫ act (incl P) m a) := by
  obtain ⟨w,e⟩ := (emb_act _ m (emb_incl P) _).range q fun X =>
    ⟨⟨P.lift (q.F.obj X).obj (h X), fun _ _ f => refl _ ((q.F.obj X).property f)⟩, rfl⟩
  exact fun t => ⟨w,e.symm ▸ t⟩

section
variable [IsExact (PCat.sub P)]

lemma rising_data (p : ClosedPair P) :
    RelativeData (monos (PCat.sub P)) (rising p) (incl P) where
  emb := emb_incl _
  source := fun _ => closed_monos.isExact
  target := fun _ => (closed_rising p).exact
  maps := fun _ _ _ h =>
    let ⟨Z,_,s⟩ := h
    ⟨_,_,s.base,Z.property⟩
  empty := contract_monos
  pieces a := by
    obtain ⟨Q,_,s⟩ := first_adMono (a := a) p
    let M := rising p
    let q : M.strings a ⟶ M.strings a :=
      ⟨Q,s.exactRight (M.atVertex 0 ≫ M.constants a).exact .id⟩
    refine ⟨0, pieces_range _ ?_ q ?_ (.inl ⟨_,_,s⟩)⟩
    · rintro _ _ _ ⟨_,_,u,h⟩; exact AdMono.by_full u h
    · exact fun X i =>
        Up.cok (X.property _) p.toClosedSums ((s.app X).base.app i)

lemma falling_data (p : ClosedPair P) :
    RelativeData (epis (PCat.sub P)) (falling p) (incl P) where
  emb := emb_incl _
  source := fun _ => closed_epis.isExact
  target := fun _ => (closed_falling p).exact
  maps := fun _ _ _ h =>
    let ⟨Z,_,s⟩ := h
    ⟨_,_,s.base,Z.property⟩
  empty := contract_epis
  pieces a := by
    obtain ⟨Q,_,s⟩ := last_adEpi (a := a) p
    let M := falling p
    let q : M.strings a ⟶ M.strings a :=
      ⟨Q,s.exactLeft .id (M.atVertex (Fin.last _) ≫ M.constants a).exact⟩
    refine ⟨Fin.last _, pieces_range _ ?_ q ?_ (.inr ⟨_,_,s⟩)⟩
    · rintro _ _ _ ⟨_,_,u,h⟩; exact AdEpi.by_full u h
    · exact fun X i =>
        Down.ker (X.property _) p.toClosedSums ((s.app X).base.app i)

end

lemma rising_qiso (p : ClosedPair P) (h : (rising p).ContractibleFlags) :
    (k.map (incl P)).Qiso := by
  have : IsExact (PCat.sub P) := p.exact
  exact (rising_data p).qiso h

lemma falling_qiso (p : ClosedPair P) (h : (falling p).ContractibleFlags) :
    (k.map (incl P)).Qiso := by
  have : IsExact (PCat.sub P) := p.exact
  exact (falling_data p).qiso h

end Relative

/-! ## Paths when moves compose -/

namespace Moves
open SC Cx
variable {C D : Type} [SmallCategory C] [SmallCategory D]
variable (M : Moves C) (N : Moves D) [M.ok.IsMultiplicative] [N.ok.IsMultiplicative]

abbrev Wide := WideSubcategory M.ok

def pathsOf : nerve M.Wide ⟶ M.Paths where
  app _ := ↾fun X =>
    ⟨X ⋙ wideSubcategoryInclusion _, fun _ _ f => (X.map f).2⟩
  naturality _ _ _ := rfl

def toWide {a} (X : M.StringCat a) : V a ⥤ M.Wide where
  obj i := ⟨X.obj.obj i⟩
  map f := ⟨_, X.property f⟩
  map_id _ := WideSubcategory.hom_ext _ (X.obj.map_id _)
  map_comp _ _ := WideSubcategory.hom_ext _ (X.obj.map_comp ..)

lemma pathsOf_qiso : (chainMap ℚ M.pathsOf).Qiso :=
  qiso_chainMap ℚ _ fun _ =>
    Function.bijective_iff_has_inverse.mpr ⟨M.toWide, fun _ => rfl, fun _ => rfl⟩

lemma contracts_wide :
    M.Contracts ↔ (aug ℚ (nerve M.Wide)).Qiso := by
  rw [← aug_map ℚ M.pathsOf]
  exact ⟨fun h => Hom.Qiso.comp h M.pathsOf_qiso, M.pathsOf_qiso.cancel_right⟩

variable {M N} {F : C ⥤ D}

def wideMap (p : M.Maps N F) : M.Wide ⥤ N.Wide where
  obj X := ⟨F.obj X.obj⟩
  map f := ⟨_, p f.2⟩
  map_id _ := WideSubcategory.hom_ext _ (F.map_id _)
  map_comp _ _ := WideSubcategory.hom_ext _ (F.map_comp ..)

lemma chainsMap_qiso (p : M.Maps N F) (h : (barMap (wideMap p)).Qiso) :
    (chainsMap p).Qiso := by
  apply M.pathsOf_qiso.cancel_right
  have e : M.pathsOf ≫ pathsMap p = nerveMap (wideMap p) ≫ N.pathsOf := rfl
  rw [chainsMap, ← chainMap_comp, e, chainMap_comp]
  exact N.pathsOf_qiso.comp h

end Moves

namespace Resolution
open SC
open scoped ZeroObject

variable {C D : Type} [SmallCategory C] [SmallCategory D]

lemma zigzag {F : C ⥤ C} (u : F ⟶ 𝟭 C) (x : C)
    (v : F ⟶ (Functor.const C).obj x) :
    (aug ℚ (nerve C)).Qiso := by
  apply aug_qiso ℚ (ComposableArrows.mk₀ x)
  intro i
  change (barMap ((Functor.const C).obj x)).H i = _
  rw [← barMap_H_nat v, barMap_H_nat u, barMap_id, Cx.Hom.id_H]

open CostructuredArrow

lemma zigzag_comma {S : C ⥤ D} {d : D} {F : CostructuredArrow S d ⥤ C}
    (u : F ⟶ proj S d) {c : C} (f : S.obj c ⟶ d)
    (v : F ⟶ (Functor.const _).obj c)
    (h : ∀ x, S.map (v.app x) ≫ f = S.map (u.app x) ≫ x.hom) :
    (aug ℚ (nerve (CostructuredArrow S d))).Qiso := by
  let G : CostructuredArrow S d ⥤ CostructuredArrow S d := {
    obj x := mk (S.map (u.app x) ≫ x.hom)
    map {x y} g := homMk (F.map g) (by
      change _ ≫ (S.map _ ≫ _) = S.map _ ≫ x.hom
      erw [← Category.assoc, ← S.map_comp, u.naturality, S.map_comp, Category.assoc]
      congr 1
      exact w g)
    map_id _ := hom_ext _ _ (F.map_id _)
    map_comp _ _ := hom_ext _ _ (F.map_comp ..) }

  exact zigzag (F := G)
    ⟨fun x => homMk (u.app x) rfl, fun _ _ g => hom_ext _ _ (u.naturality g)⟩
    (mk f)
    ⟨fun x => homMk (v.app x) (h x), fun _ _ g => hom_ext _ _ (v.naturality g)⟩

variable [Preadditive C] [Probes C] [IsExact C]
variable {X Y Z : C} {P : ObjectProperty C} (p : Resolves P)

include p in
lemma down {f : X ⟶ Y} (x : P X) (e : AdEpi f) : Down P f := by
  obtain ⟨_,_,_,b,s,k,a⟩ := p.cover Y
  obtain ⟨_,_,_,_,sq,_,t⟩ := s.pull f
  obtain ⟨_,_,u⟩ := e
  obtain ⟨_,_,v⟩ := sq.ker u
  exact ⟨_,_,u,p.kernel v (p.middle t k x) a⟩

section
variable (M : Moves C) (eqv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M.ok f ↔ Down P f)

include p eqv in
lemma mult : M.ok.IsMultiplicative where
  id_mem _ := M.iso _
  comp_mem _ _ a b :=
    (eqv _).mpr (((eqv _).mp a).comp ((eqv _).mp b) p.toClosedExt)

variable [M.ok.IsMultiplicative]

def small (P : ObjectProperty C) (M : Moves C) [M.ok.IsMultiplicative] :
    ObjectProperty M.Wide := fun X => P X.obj

include p eqv

lemma small_aug : (aug ℚ (nerve (small P M).FullSubcategory)).Qiso := by
  refine zigzag (𝟙 _) ⟨⟨0⟩,p.zero (isZero_zero C)⟩ ?_
  exact {
    app X := ⟨⟨0,(eqv _).mpr (down p X.property (.of_isZero (isZero_zero C) _))⟩⟩
    naturality _ _ _ := by ext; exact (isZero_zero C).eq_of_tgt ..
  }

lemma comma_aug (x : M.Wide) :
    (aug ℚ (nerve (CostructuredArrow (small P M).ι x))).Qiso := by
  obtain ⟨A,B,i,r,s,a,b⟩ := p.cover x.obj
  let J := CostructuredArrow (small P M).ι x
  let constF := Functor.const J (C := C)
  have S : SES (constF.map i) (constF.map r) := (ses_app_iff ..).mpr fun _ => s
  let L : J ⥤ C := proj _ _ ⋙ (small P M).ι ⋙ wideSubcategoryInclusion _
  let q : L ⟶ constF.obj x.obj := {
    app y := y.hom.hom
    naturality y _ g := (congrArg (·.hom) (w g)).trans (Category.comp_id _).symm }
  obtain ⟨G,v,u,j,sq,_,t⟩ := S.pull q
  have inP (y) : P (G.obj y) := p.middle (t.app y) a y.left.property

  have ok {y z : J} (g : y ⟶ z) : M.ok (G.map g) := by
    refine (eqv _).mpr (down p (inP _) ?_)
    exact (t.app y).adEpiMid (t.app z)
      (j.naturality g).symm (u.naturality g).symm (.of_iso (𝟙 A))
      ((eqv _).mp g.left.hom.2).epi
  have ve : AdEpi v :=
    sq.adEpi_iff.mpr ((adEpi_app_iff q).mpr fun y => ((eqv _).mp y.hom.2).epi)
  let F : J ⥤ (small P M).FullSubcategory := {
    obj y := ⟨⟨G.obj y⟩,inP y⟩
    map g := ⟨⟨G.map g,ok g⟩⟩
    map_id _ := by ext; exact G.map_id _
    map_comp _ _ := by ext; exact G.map_comp ..
  }
  exact zigzag_comma (S := (small P M).ι) (F := F) (c := ⟨⟨B⟩,b⟩)
    { app := fun y => ⟨⟨u.app y,
        (eqv _).mpr (down p (inP y) (t.app y).adEpi)⟩⟩
      naturality := fun _ _ g => by ext; exact u.naturality g }
    ⟨r,(eqv _).mpr ⟨_,_,s,a⟩⟩
    { app := fun y => ⟨⟨v.app y, (eqv _).mpr (down p (inP y) (ve.app y))⟩⟩
      naturality := fun _ _ g => by ext; exact v.naturality g }
    (fun y => WideSubcategory.hom_ext _ (NatTrans.congr_app sq.comm y))

end

include p in
lemma contracts (M : Moves C) (eqv : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), M.ok f ↔ Down P f) :
    M.Contracts := by
  have := mult p M eqv
  apply M.contracts_wide.mpr
  apply (quillenA ℚ _ (comma_aug p M eqv)).cancel_right
  rw [aug_map]
  exact small_aug p M eqv

end Resolution

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags
open Simplicial Slot
open scoped ZeroObject

variable {a : SimplexCategory} {C : PCat}

def jump (j : V a) : a ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => if j ≤ i then 1 else 0, by
      intro x y h; by_cases e : j ≤ x
      · simp [e,e.trans h]
      · simp [e]⟩

lemma jump_val (j i : V a) :
    (jump j).toOrderHom i = if j ≤ i then 1 else 0 := rfl

variable [HasZeroObject C]

/-- One jump. -/
def step (j : V a) : C ⟶ cat a C :=
  edgeHom (isZero_zero C) ≫ res C (jump j)

lemma step_slot (j : V a) (x : C) (s : Slot a) :
    ((step j).F.obj x).obj.obj s = if s.l < j ∧ j ≤ s.r then x else 0 := by
  change ((edge (isZero_zero C)).obj x).obj.obj (Slot.map (jump j) s) = _
  by_cases l : j ≤ s.l
  · have e : Slot.map (jump j) s = Slot.diag 1 := Slot.ext (ite_eq_left l) (ite_eq_left (l.trans s.le))
    rw [e, ite_eq_right (fun h => l.not_gt h.1)]; rfl
  by_cases r : j ≤ s.r
  · have e : Slot.map (jump j) s = total _ := Slot.ext (ite_eq_right l) (ite_eq_left r)
    rw [e, ite_eq_left ⟨lt_of_not_ge l,r⟩]; rfl
  · have e : Slot.map (jump j) s = Slot.diag 0 := Slot.ext (ite_eq_right l) (ite_eq_right r)
    rw [e, ite_eq_right (fun h => r h.2)]; rfl

lemma step_head {j : V a} (hj : 0 < j) (x : C) :
    ((step j).F.obj x).obj.obj (head j) = x :=
  (step_slot ..).trans (ite_eq_left ⟨hj, le_rfl⟩)

lemma step_embed (j : V a) (x : C) :
    IsIso (((step j).F.obj x).embed j) := by
  apply (ses_ambient ..).isIso_fst
  rw [step_slot, ite_eq_right (fun h => lt_irrefl j h.1)]
  exact isZero_zero C

lemma step_before (i j : V a) (h : i < j) (x : C) :
    IsZero (((step j).F.obj x).obj.obj (head i)) := by
  rw [step_slot, ite_eq_right (fun H => h.not_ge H.2)]
  exact isZero_zero C

lemma step_lift {j : V a} {x : C} (X : Flags a C)
    (f : ((step j).F.obj x).obj.obj (head j) ⟶ X.obj.obj (head j)) :
    ∃ u : (step j).F.obj x ⟶ X, u.hom.app (head j) = f := by
  have := step_embed j x
  let Y := (step j).F.obj x
  have h (i : V a) : ∃ g, g ≫ X.embed i = Y.embed i ≫ inv (Y.embed j) ≫ f ≫ X.embed j := by
    rcases lt_or_ge i j with l|l
    · exact ⟨0,(step_before _ _ l x).eq_of_src ..⟩
    · exact ⟨Y.embed i ≫ inv (Y.embed j) ≫ f ≫ X.obj.map (headMap l), by simp [headMap_embed]⟩
  obtain ⟨u,e⟩ := lift_heads _ h
  exact ⟨u, (X.ses_ambient j).inj.cancel.mp (by rw [app_embed,e,IsIso.hom_inv_id_assoc])⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Flags

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
open PCat
open scoped ZeroObject

/-! ## Resolution on flags -/

variable {C : PCat} {a : SimplexCategory}

/-- Test every subquotient slot. -/
def slots (P : ObjectProperty C) (a) : ObjectProperty (Flags a C) :=
  fun X => ∀ s, P (X.obj.obj s)

variable {P : ObjectProperty C}

lemma closedExt_slots (p : ClosedExt P) : ClosedExt (slots P a) where
  zero h s := p.zero ((Flags.zero_iff _).mp h s)
  middle t x z s := p.middle (t.base.app s) (x s) (z s)

variable [IsExact C]

open Slot Flags

namespace Resolution

variable (p : Resolves P)
include p

lemma local_epi (X : Flags a C) (s : Slot a) :
    ∃ (Y : Flags a C) (f : Y ⟶ X), slots P a Y ∧ AdEpi (f.hom.app s) := by
  rcases s.le.eq_or_lt with e|lt
  · have hz : IsZero (X.obj.obj s) := by
      rw [show s = Slot.diag s.r from Slot.ext e rfl]
      exact X.isFlag.diag_zero _
    exact ⟨0,0,(closedExt_slots p.toClosedExt).zero (isZero_zero _), .of_isZero hz _⟩
  obtain ⟨_,B,_,v,t,_,b⟩ := p.cover (X.obj.obj (head s.r))
  let Y := (step s.r).F.obj B
  obtain ⟨f,q⟩ := step_lift X (eqToHom (step_head ((Fin.zero_le _).trans_lt lt) B) ≫ v)
  refine ⟨Y,f,?_,?_⟩
  · intro u; dsimp only [Y]; rw [step_slot]
    split; exact b; exact p.zero (isZero_zero C)

  · have := (Y.ses_head s).isIso_snd (step_before _ _ lt B)
    rw [← IsIso.inv_hom_id_assoc (Y.obj.map (fromHead s)) (f.hom.app s),
      f.hom.naturality, q]
    exact (AdEpi.of_iso _).comp
      (((AdEpi.of_iso _).comp t.adEpi).comp (X.ses_head s).adEpi)

lemma flag_epi (X : Flags a C) :
    ∃ (Y : Flags a C) (f : Y ⟶ X), slots P a Y ∧ AdEpi f := by
  classical
  suffices ∀ S : Finset (Slot a),
      ∃ (Y : Flags a C) (f : Y ⟶ X), slots P a Y ∧ ∀ s ∈ S, AdEpi (f.hom.app s) by
    let fin := Fintype.ofFinite (Slot a)
    obtain ⟨_,_,y,h⟩ := this Finset.univ
    exact ⟨_,_,y,(epi_iff _).mpr (fun s => h s (Finset.mem_univ _))⟩
  have hs := closedExt_slots (a := a) p.toClosedExt
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,hs.zero (isZero_zero _), by simp⟩
  | @insert s S _ ih =>
    obtain ⟨Y,f,y,h⟩ := local_epi p X s
    obtain ⟨Z,g,z,k⟩ := ih
    let b := BiprodData.std Y Z
    refine ⟨_,b.desc f g,hs.sums.sum b y z, ?_⟩
    intro t ht
    change AdEpi ((eval (C := C) t).F.map (b.desc f g))
    have : ((eval t).F : Flags a C ⥤ C).Additive := (eval t).exact.add
    rcases Finset.mem_insert.mp ht with rfl|mem
    · rw [← b.push_desc]; exact h.desc ..
    · rw [show b.desc f g = b.swap.desc g f from add_comm _ _, ← b.swap.push_desc]
      exact (k t mem).desc ..

lemma on_flags : Resolves (slots P a) where
  toClosedExt := closedExt_slots p.toClosedExt
  kernel t y z s := p.kernel (t.base.app s) (y s) (z s)
  cover X := by
    obtain ⟨Y,f,y,_,_,t⟩ := flag_epi p X
    exact ⟨_,_,_,_,t,fun s =>
      (down p (y s) (t.base.app s).adEpi).ker p.sums (t.base.app s), y⟩

end Resolution

lemma flags_fall_iff (p : ClosedPair P) {X Y : Flags a C} (f : X ⟶ Y) :
    ((falling p).flags a).ok f ↔ Down (slots P a) f := by
  constructor
  · intro h
    obtain ⟨_,_,t⟩ := (epi_iff f).mpr fun s => Down.epi (h s)
    exact ⟨_,_,t,fun s => Down.ker (h s) p.toClosedSums (t.base.app s)⟩
  · rintro ⟨_,_,t,l⟩ s; exact ⟨_,_,t.base.app s,l s⟩

lemma flags_rise_iff (p : ClosedPair P) {X Y : Flags a C} (f : X ⟶ Y) :
    ((rising p).flags a).ok f ↔ Up (slots P a) f := by
  constructor
  · intro h
    obtain ⟨_,_,t⟩ := (mono_iff f).mpr fun s => Up.mono (h s)
    exact ⟨_,_,t,fun s => Up.cok (h s) p.toClosedSums (t.base.app s)⟩
  · rintro ⟨_,_,t,l⟩ s; exact ⟨_,_,t.base.app s,l s⟩

/-- Resolution. -/
theorem resolution (p : Resolves P) : (k.map (incl P)).Qiso :=
  Relative.falling_qiso (.of_ext p.toClosedExt)
    fun _ => Resolution.contracts (Resolution.on_flags p) _ (fun _ _ f => flags_fall_iff (.of_ext p.toClosedExt) f)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Construction
