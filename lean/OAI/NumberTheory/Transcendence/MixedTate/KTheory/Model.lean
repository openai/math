module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.CoreAdditive
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSituations
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactDiagrams
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactProduct
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism
public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeFiber

/-!
# Exact category K interface

This file specifies a strictly functorial chain complex K with the
properties needed to produce a `RingKModel`. This is an auxiliary for
the motivic argument; we do not require a comparison with other
definitions of algebraic K-theory.

* `ExactKData`: functorial complex and homotopies for natural isomorphisms
* `AdditiveK`: also additive on cohomology for SES
* `ExactKModel`: additional structure (e.g. core suspension) and results
  (resolution, dévissage, localization, split computation, continuity)
* `HasExactKModel`: assembly node
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits


namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory
open Cx SC
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight whiskerLeft whiskerRight)

/-- Rational chain complexes assigned to categories with probes. Only
ask functoriality on exact functors (but the map is total for convenience).
This part does not require the categories themselves to satisfy the exact
category axioms. The prism has dPrism + Prism d = target - source. -/
structure ExactKData where
  K (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : Cx.{0}
  [rational (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : (K C).Scalar ℚ]
  map {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    (F : C ⥤ D) : K C ⟶ K D
  map_id (C : Type) [SmallCategory C] [Preadditive C] [Probes C] :
    map (𝟭 C) = 𝟙 _
  map_comp {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
    {F : C ⥤ D} {G : D ⥤ E} :
    IsExactFn F → IsExactFn G → map (F ⋙ G) = map F ≫ map G
  map_zero {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {F : C ⥤ D} :
    (∀ x, IsZero (F.obj x)) → map F = 0
  prism {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {F G : C ⥤ D} (e : F ≅ G) : Homotopy (map G) (map F)
  prism_left {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
    {L : E ⥤ C} {F G : C ⥤ D}
    (hL : IsExactFn L) (hF : IsExactFn F)
    (e : F ≅ G) {i : ℤ} (x : (K E).E i) :
    (prism (isoWhiskerLeft L e)).s i x = (prism e).s i ((map L).f i x)
  prism_right {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
    {F G : C ⥤ D} {R : D ⥤ E}
    (hF : IsExactFn F) (hR : IsExactFn R)
    (e : F ≅ G) {i : ℤ} (x : (K C).E i) :
    (prism (isoWhiskerRight e R)).s i x = (map R).f _ ((prism e).s i x)
  prism_zero {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {F G : C ⥤ D}
    (hF : ∀ x, IsZero (F.obj x)) (e : F ≅ G)
    (i : ℤ) : (prism e).s i = 0

attribute [instance] ExactKData.rational

/-- Including additivity for short exact sequences of exact functors. -/
structure AdditiveK extends ExactKData where
  additivity {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D] [IsExact D]
    {F G H : C ⥤ D}
    (hF : IsExactFn F) (hG : IsExactFn G) (hH : IsExactFn H)
    (u : F ⟶ G) (v : G ⟶ H)
    (s : ∀ x, SES (u.app x) (v.app x)) (i : ℤ) :
    (map G).H i = (map F).H i + (map H).H i

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
variable {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
variable {I : Type} [Groupoid.{0} I] {J : Type} [Groupoid.{0} J]
variable {i j : ℤ}

namespace ExactKData

variable (M : ExactKData) {F G : C ⥤ D}

lemma map_H_iso (e : F ≅ G) (i : ℤ) : (M.map F).H i = (M.map G).H i :=
  ((M.prism e).H_eq _).symm

lemma qiso_of_equiv (h : IsExactEquiv F) : (M.map F).Qiso := by
  have := h.equiv
  refine qiso_of_inverse _ (M.map F.inv) ?_ ?_
  · intro i
    change (M.map F ≫ M.map F.inv).H i = _
    rw [← M.map_comp h.exact h.inv.exact, ← M.map_H_iso (G := F ⋙ F.inv) F.asEquivalence.unitIso,
      M.map_id, id_H]
  · intro i
    change (M.map F.inv ≫ M.map F).H i = _
    rw [← M.map_comp h.inv.exact h.exact, M.map_H_iso (F := F.inv ⋙ F) F.asEquivalence.counitIso,
      M.map_id, id_H]

lemma prism_congr {F' G' : C ⥤ D} (e : F ≅ G) (e' : F' ≅ G')
    (p : F = F') (q : G = G')
    (h : ∀ x, e.hom.app x ≫ eqToHom (by rw [q]) =
              eqToHom (by rw [p]) ≫ e'.hom.app x) (i : ℤ) :
    (M.prism e).s i = (M.prism e').s i := by
  subst F' G'
  have : e = e' := by
    ext x
    simpa using h x
  rw [this]

/-- Reduced prism for a natural automorphism. -/
def loop (e : F ≅ F) (i : ℤ) : (M.K C).E i →+ (M.K D).E (i-1) :=
  (M.prism e).s i - (M.prism (.refl F)).s i

@[simp] lemma loop_refl (F : C ⥤ D) (i : ℤ) : M.loop (.refl F) i = 0 := sub_self _

lemma loop_congr (e : F ≅ F) (e' : G ≅ G)
    (p : F = G)
    (h : ∀ x, e.hom.app x ≫ eqToHom (by rw [p]) =
              eqToHom (by rw [p]) ≫ e'.hom.app x) (i : ℤ) :
    M.loop e i = M.loop e' i := by
  subst G
  rw [loop, loop, M.prism_congr _ e' rfl rfl h]

lemma loop_d (e : F ≅ F) (h : i+1=j) (x : (M.K C).E i) :
    M.loop e j ((M.K C).d h x) = -(M.K D).d (by omega) (M.loop e i x) := by
  simp [loop, Homotopy.s_d, sub_eq_add_neg]
  exact add_comm ..

lemma loop_left {L : E ⥤ C} (hL : IsExactFn L) (hF : IsExactFn F)
    (e : F ≅ F) (x : (M.K E).E i) :
    M.loop (isoWhiskerLeft L e) i x = M.loop e i ((M.map L).f i x) := by
  simp only [loop, AddMonoidHom.sub_apply, ← M.prism_left hL hF]
  rfl

lemma loop_right {R : D ⥤ E} (hF : IsExactFn F) (hR : IsExactFn R)
    (e : F ≅ F) (x : (M.K C).E i) :
    M.loop (isoWhiskerRight e R) i x = (M.map R).f _ (M.loop e i x) := by
  simp only [loop, AddMonoidHom.sub_apply, map_sub, ← M.prism_right hF hR]
  rw [show isoWhiskerRight (.refl F) R = .refl _ by ext; exact R.map_id _]

/-- Reduced prism as a map from shift. -/
def loopMap (e : F ≅ F) : (M.K C).shift 1 ⟶ M.K D where
  f i := ((M.K D).reindex (add_sub_cancel_right i _)).comp
    ((M.loop e (i+1)).comp shift.val)
  comm h x := by simp [loop_d]

lemma loopMap_f (e : F ≅ F) (x : ((M.K C).shift 1).E i) :
    (M.loopMap e).f i x =
      (M.K D).reindex (by omega) (M.loop e _ (shift.val x)) := rfl

@[simp] lemma loopMap_refl (F : C ⥤ D) : M.loopMap (.refl F) = 0 := by
  ext; simp [loopMap_f]

lemma loopMap_congr (e : F ≅ F) (e' : G ≅ G)
    (p : F = G)
    (h : ∀ x, e.hom.app x ≫ eqToHom (by rw [p]) =
              eqToHom (by rw [p]) ≫ e'.hom.app x) :
    M.loopMap e = M.loopMap e' := by
  ext; rw [loopMap_f, loopMap_f, M.loop_congr e e' p h]

lemma loopMap_left {L : E ⥤ C} (hL : IsExactFn L) (hF : IsExactFn F) (e : F ≅ F) :
    M.loopMap (isoWhiskerLeft L e) =
      (M.map L).shift 1 ≫ M.loopMap e := by
  ext; simp [loopMap_f, M.loop_left hL hF]

lemma loopMap_right {R : D ⥤ E} (hF : IsExactFn F) (hR : IsExactFn R) (e : F ≅ F) :
    M.loopMap (isoWhiskerRight e R) =
      M.loopMap e ≫ M.map R := by
  ext; simp [loopMap_f, M.loop_right hF hR]

lemma null_zero (h : IsExactFn F) :
    (M.map F).comp (M.map (Null F).ι) = 0 := by
  change M.map _ ≫ _ = _
  rw [← M.map_comp (.full_ι _) h]
  exact M.map_zero fun x => x.property

lemma H_id (x : (M.K C).H i) : (M.map (𝟭 C)).H i x = x := by
  rw [M.map_id, id_H]; rfl

lemma H_comp {G : D ⥤ E} (hF : IsExactFn F) (hG : IsExactFn G)
    (x : (M.K C).H i) :
    (M.map (F ⋙ G)).H i x = (M.map G).H i ((M.map F).H i x) := by
  rw [M.map_comp hF hG, comp_H]; rfl

lemma H_zero (hF : ∀ x, IsZero (F.obj x)) (x : (M.K C).H i) :
    (M.map F).H i x = 0 := by rw [M.map_zero hF]; simp

end ExactKData

lemma IsExactFn.of_isZero {F : C ⥤ D} (h : ∀ x, IsZero (F.obj x)) :
    IsExactFn F where
  add := ⟨(h _).eq_of_src _ _⟩
  map {x y z f g} _ := by
    have : IsIso (F.map g) := ⟨0, (h _).eq_of_src .., (h _).eq_of_src ..⟩
    exact SES.of_zero_left (h _) _ _

namespace AdditiveK

variable [IsExact C] [IsExact D] (M : AdditiveK)

lemma biprod {F G H : C ⥤ D} (hF : IsExactFn F) (hG : IsExactFn G)
    (b : BiprodData F G H) (i : ℤ) :
    (M.map H).H i = (M.map F).H i + (M.map G).H i :=
  M.additivity hF (hF.sum hG b) hG b.inl b.snd (fun x => (b.app x).ses) i

open CategoryTheory.Prod
open scoped ZeroObject

/-- Additivity for binary products. -/
lemma product (i : ℤ) :
    Function.Bijective fun x =>
      ((M.map (fst C D)).H i x, (M.map (snd C D)).H i x) := by
  let F : C ⥤ C × D := (𝟭 C).prod' ((Functor.const C).obj 0)
  let G : D ⥤ C × D := ((Functor.const D).obj 0).prod' (𝟭 D)
  have hF : IsExactFn F := .pair .id (.of_isZero (fun _ => isZero_zero D))
  have hG : IsExactFn G := .pair (.of_isZero (fun _ => isZero_zero C)) .id
  let u : fst C D ⋙ F ⟶ 𝟭 (C × D) := {
    app x := (𝟙 _, 0)
    naturality x y f := by
      exact hom_ext (show f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1 by simp)
        ((isZero_zero D).eq_of_src ..) }
  let v : 𝟭 (C × D) ⟶ snd C D ⋙ G := {
    app x := (0, 𝟙 _)
    naturality x y f := hom_ext ((isZero_zero C).eq_of_tgt ..)
      (show f.2 ≫ 𝟙 _ = 𝟙 _ ≫ f.2 by simp) }
  have h := M.additivity (.comp .fst hF) .id (.comp .snd hG) u v
    (fun x => (ses_prod_iff ..).mpr
      ⟨.of_zero_right (isZero_zero C) (𝟙 x.1) 0,
       .of_zero_left (isZero_zero D) 0 (𝟙 x.2)⟩) i
  constructor
  · apply Function.LeftInverse.injective
      (g := fun z => (M.map F).H i z.1 + (M.map G).H i z.2)
    intro x
    dsimp only
    rw [← M.H_comp .fst hF, ← M.H_comp .snd hG, ← AddMonoidHom.add_apply, ← h, M.H_id]
  · rintro ⟨x, y⟩
    refine ⟨(M.map F).H i x + (M.map G).H i y, ?_⟩
    dsimp only
    rw [map_add, map_add, ← M.H_comp hF .fst, ← M.H_comp hG .fst,
      ← M.H_comp hF .snd, ← M.H_comp hG .snd]
    rw [M.H_zero (F := G ⋙ fst C D) (fun _ => isZero_zero C),
      M.H_zero (F := F ⋙ snd C D) (fun _ => isZero_zero D),
      add_zero, zero_add]
    exact Prod.ext (M.H_id x) (M.H_id y)

end AdditiveK

/-- Including a natural map from core chains. Its composite with
`barMap` of any groupoid is a trace, additive up to natural homotopy.
Here naturality is strict, including for the homotopy. -/
structure TraceK extends AdditiveK where
  sigma (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : bar (Core C) ⟶ K C
  sigma_map {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {F : C ⥤ D} :
    IsExactFn F → sigma C ≫ map F = barMap F.core ≫ sigma D
  sigma_prism {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {F G : C ⥤ D} (e : F ≅ G) (hF : IsExactFn F)
    {i : ℤ} (x : (bar (Core C)).E i) :
    (prism e).s i ((sigma C).f i x) =
      (sigma D).f _ ((barPrism e.core.hom).s i x)
  sigmaAdd {J : Type} [Groupoid.{0} J]
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {F G H : J ⥤ C} (u : F ⟶ G) (v : G ⟶ H)
    (s : ∀ x, SES (u.app x) (v.app x)) :
    Homotopy
      (barMap (Core.functorToCore G) ≫ sigma C)
      ((barMap (Core.functorToCore F) ≫ sigma C) +
       (barMap (Core.functorToCore H) ≫ sigma C))
  sigmaAdd_left {I : Type} [Groupoid.{0} I] {J : Type} [Groupoid.{0} J]
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    (L : I ⥤ J) {F G H : J ⥤ C} (u : F ⟶ G) (v : G ⟶ H)
    (s : ∀ x, SES (u.app x) (v.app x)) {i : ℤ} (z : (bar I).E i) :
    (sigmaAdd (whiskerLeft L u) (whiskerLeft L v) (fun _ => s _)).s i z =
      (sigmaAdd u v s).s i ((barMap L).f i z)
  sigmaAdd_right {J : Type} [Groupoid.{0} J]
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
    {R : C ⥤ D} (hR : IsExactFn R)
    {F G H : J ⥤ C} (u : F ⟶ G) (v : G ⟶ H)
    (s : ∀ x, SES (u.app x) (v.app x)) {i : ℤ} (z : (bar J).E i) :
    (sigmaAdd (whiskerRight u R) (whiskerRight v R) (fun x => hR.map (s x))).s i z =
      (map R).f _ ((sigmaAdd u v s).s i z)

namespace TraceK
variable (M : TraceK)

/-- Trace map. -/
def tr (F : J ⥤ C) : bar J ⟶ M.K C :=
  barMap (Core.functorToCore F) ≫ M.sigma C

lemma tr_right {R : C ⥤ D} (h : IsExactFn R) (F : J ⥤ C) :
    M.tr (F ⋙ R) = M.tr F ≫ M.map R := by
  rw [tr, tr, Category.assoc, M.sigma_map h, ← Category.assoc]
  exact congrArg (fun a => a ≫ M.sigma D)
    (barMap_comp (Core.functorToCore F) R.core)

omit [Preadditive C] [Probes C] in
lemma toCore_left (L : I ⥤ J) (F : J ⥤ C) :
    Core.functorToCore (L ⋙ F) = L ⋙ Core.functorToCore F :=
  Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (Core.hom_ext rfl))

lemma tr_left (L : I ⥤ J) (F : J ⥤ C) :
    M.tr (L ⋙ F) = barMap L ≫ M.tr F := by
  rw [tr, tr, toCore_left, barMap_comp, ← Category.assoc]
  rfl

lemma sigma_eq : M.sigma C = M.tr (Core.inclusion C) := by
  rw [tr]
  change _ = barMap (𝟭 (Core C)) ≫ M.sigma C
  rw [barMap_id]
  exact (Category.id_comp _).symm

omit [Preadditive C] [Probes C] in
/-- Lift a natural iso on functors from a groupoid. -/
def toCoreHom {F G : J ⥤ C} (e : F ≅ G) :
    Core.functorToCore F ⟶ Core.functorToCore G where
  app x := ⟨e.app x⟩
  naturality _ _ f := Core.hom_ext (e.hom.naturality f)

/-- Homotopy for naturally isomorphic trace inputs. -/
def trIso {F G : J ⥤ C} (e : F ≅ G) :
    Homotopy (M.tr G) (M.tr F) :=
  (barPrism (toCoreHom e)).post (M.sigma C)

lemma trIso_s {F G : J ⥤ C} (e : F ≅ G) (x : (bar J).E i) :
    (M.trIso e).s i x =
      (M.sigma C).f _ ((barPrism (toCoreHom e)).s i x) := rfl

lemma trIso_right {R : C ⥤ D} (h : IsExactFn R)
    {F G : J ⥤ C} (e : F ≅ G) (x : (bar J).E i) :
    (M.trIso (isoWhiskerRight e R)).s i x =
      (M.map R).f _ ((M.trIso e).s i x) := by
  rw [trIso_s, trIso_s]
  change (M.sigma D).f _ ((barPrism (whiskerRight (toCoreHom e) R.core)).s i x) = _
  rw [barPrism_right]
  exact congrArg (fun a => a.f _ ((barPrism (toCoreHom e)).s i x)) (M.sigma_map h).symm

lemma trIso_left (L : I ⥤ J) {F G : J ⥤ C} (e : F ≅ G)
    (x : (bar I).E i) :
    (M.trIso (isoWhiskerLeft L e)).s i x =
      (M.trIso e).s i ((barMap L).f i x) := by
  rw [trIso_s, trIso_s, ← barPrism_left]
  rw [barPrism_congr (toCoreHom (isoWhiskerLeft L e))
    (whiskerLeft L (toCoreHom e)) (toCore_left L F) (toCore_left L G)]
  ext y
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  change (e.hom.app (L.obj y)) ≫ 𝟙 _ = 𝟙 _ ≫ (e.hom.app (L.obj y))
  simp

lemma prism_tr {F G : C ⥤ D} (e : F ≅ G) (hF : IsExactFn F)
    (L : J ⥤ C) (x : (bar J).E i) :
    (M.prism e).s i ((M.tr L).f i x) =
      (M.trIso (isoWhiskerLeft L e)).s i x := by
  rw [tr, comp_f, AddMonoidHom.comp_apply, M.sigma_prism e hF, trIso_s, ← barPrism_left]
  rfl

lemma trIso_congr {F G F' G' : J ⥤ C} (e : F ≅ G) (e' : F' ≅ G')
    (p : F = F') (q : G = G')
    (h : ∀ x, e.hom.app x ≫ eqToHom (by rw [q]) =
              eqToHom (by rw [p]) ≫ e'.hom.app x) (i : ℤ) :
    (M.trIso e).s i = (M.trIso e').s i := by
  subst F' G'
  have : e = e' := by ext x; simpa using h x
  rw [this]

lemma tr_barPrism {F G : I ⥤ J} (e : F ≅ G) (L : J ⥤ C)
    (x : (bar I).E i) :
    (M.tr L).f _ ((barPrism e.hom).s i x) =
      (M.trIso (isoWhiskerRight e L)).s i x := by
  rw [tr, comp_f, AddMonoidHom.comp_apply, ← barPrism_right, trIso_s]
  rw [barPrism_congr (toCoreHom (isoWhiskerRight e L))
    (whiskerRight e.hom (Core.functorToCore L)) (toCore_left F L) (toCore_left G L)]
  ext y
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  change L.map (e.hom.app y) ≫ 𝟙 _ = 𝟙 _ ≫ L.map (e.hom.app y)
  simp

lemma tr_zero {F : J ⥤ C} (h : ∀ x, IsZero (F.obj x)) :
    M.tr F = 0 := by
  let P : ObjectProperty C := fun x => IsZero x
  change M.tr ((P.lift F h) ⋙ P.ι) = _
  rw [M.tr_right (.full_ι P), M.map_zero (fun x : P.FullSubcategory => x.property)]
  simp

lemma sigmaAdd_congr {F G H F' G' H' : J ⥤ C}
    (u : F ⟶ G) (v : G ⟶ H) (s : ∀ x, SES (u.app x) (v.app x))
    (u' : F' ⟶ G') (v' : G' ⟶ H') (s' : ∀ x, SES (u'.app x) (v'.app x))
    (p : F = F') (q : G = G') (r : H = H')
    (h : ∀ x, u.app x ≫ eqToHom (by rw [q]) = eqToHom (by rw [p]) ≫ u'.app x)
    (k : ∀ x, v.app x ≫ eqToHom (by rw [r]) = eqToHom (by rw [q]) ≫ v'.app x)
    (i : ℤ) :
    (M.sigmaAdd u v s).s i = (M.sigmaAdd u' v' s').s i := by
  subst F' G' H'
  have hu : u = u' := by ext x; simpa using h x
  have hv : v = v' := by ext x; simpa using k x
  subst u' v'
  rfl

lemma tr_add {F G H : J ⥤ C}
    (u : F ⟶ G) (v : G ⟶ H) (s : ∀ x, SES (u.app x) (v.app x)) (i : ℤ) :
    (M.tr G).H i = (M.tr F).H i + (M.tr H).H i := by
  rw [← Hom.add_H]
  exact (M.sigmaAdd u v s).H_eq i

lemma sigma_isAdditive (i : ℤ) : IsAdditive ((M.sigma C).H i) := by
  intro J _ F G H b x
  have h := M.tr_add b.inl b.snd (fun x => (b.app x).ses) i
  simp only [tr, comp_H] at h
  exact DFunLike.congr_fun h x

end TraceK

/-! ## Full model -/

/-- The model including localization and split computation.

* Resolution and dévissage are one-step; these are intended to be
  iterated.
* Continuity for directed unions has surjectivity and eventual vanishing
  formulations; this refers to actual (not essential) unions.
* The localization sequence is induced by strict zero composite. The
  boundary formula says that for a loop coming from a SES morphism u,
  passing through the boundary gives (minus) the map induced by the
  cokernel Q.
* In the split exact case `sigma` is universal for the biproduct relations
  in every degree. -/
structure ExactKModel extends TraceK where
  union_surj {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {I : Type} [Nonempty I] (P : I → ObjectProperty C)
    (dir : Directed (· ≤ ·) P)
    (cover : ∀ x, ∃ t, P t x)
    {i : ℤ} (x : (K C).H i) :
    ∃ t y, (map (P t).ι).H i y = x
  union_zero {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
    {I : Type} (P : I → ObjectProperty C)
    (dir : Directed (· ≤ ·) P)
    (cover : ∀ x, ∃ t, P t x)
    (s : I) {i : ℤ} (x : (K (P s).FullSubcategory).H i)
    (h : (map (P s).ι).H i x = 0) :
    ∃ t, ∃ le : P s ≤ P t, (map (ObjectProperty.ιOfLE le)).H i x = 0
  resolution {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C]
    {P : ObjectProperty C} : Resolves P → (map P.ι).Qiso
  devissage {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C]
    [HasAllImages C] {P : ObjectProperty C} :
    Devissage P → (map P.ι).Qiso
  localization
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C] [HasAllImages C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D] [IsExact D] [HasAllImages D]
    {F : C ⥤ D} (h : IsLoc F) :
    FiberSeq (map (Null F).ι) (map F) (.ofEq (toExactKData.null_zero h.exact))
  boundary
    {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C] [HasAllImages C]
    {D : Type} [SmallCategory D] [Preadditive D] [Probes D] [IsExact D] [HasAllImages D]
    {E : Type} [SmallCategory E] [Preadditive E] [Probes E] [IsExact E]
    {F : C ⥤ D} (h : IsLoc F)
    {G : E ⥤ C} {Q : E ⥤ (Null F).FullSubcategory}
    (hG : IsExactFn G) (hQ : IsExactFn Q)
    (u : G ⟶ G) (v : G ⟶ Q ⋙ (Null F).ι)
    (s : ∀ x, SES (u.app x) (v.app x))
    (e : G ⋙ F ≅ G ⋙ F) (he : ∀ x, F.map (u.app x) = e.hom.app x)
    {i j : ℤ} (d : i+1=j) (x : ((K E).shift 1).H i) :
    (localization h).δ d ((toExactKData.loopMap e).H i x) =
      - (map Q).H j (shift.HEquiv _ d x)
  split {C : Type} [SmallCategory C] [Preadditive C] [Probes C] [IsExact C]
    (h : SplitExact C) (i : ℤ) :
    IsUniversal ((sigma C).H i)

/-- Assembly node. -/
def HasExactKModel : Prop := Nonempty ExactKModel

namespace ExactKModel

variable (M : ExactKModel)

/-- To prove excision between localizations, suffice to compare K of kernels.
All comparison squares are required to commute strictly. -/
lemma loc_exc
    [IsExact C] [HasAllImages C] [IsExact D] [HasAllImages D]
    {A : Type} [SmallCategory A] [Preadditive A] [Probes A] [IsExact A] [HasAllImages A]
    {B : Type} [SmallCategory B] [Preadditive B] [Probes B] [IsExact B] [HasAllImages B]
    {F : C ⥤ D} {G : A ⥤ B} (hF : IsLoc F) (hG : IsLoc G)
    {U : (Null F).FullSubcategory ⥤ (Null G).FullSubcategory}
    {V : C ⥤ A} {W : D ⥤ B}
    (hU : IsExactFn U) (hV : IsExactFn V) (hW : IsExactFn W)
    (l : (Null F).ι ⋙ V = U ⋙ (Null G).ι)
    (r : F ⋙ W = V ⋙ G)
    (h : (M.map U).Qiso) :
    IsCart (M.map F) (M.map V) (M.map W) (M.map G) := by
  refine (FiberSeq.isCart_iff _ _ _ ?_ ?_ (M.localization hF) (M.localization hG)
    (by simp)).mpr h
  · exact ((M.map_comp hU (.full_ι _)).symm.trans (congrArg _ l.symm)).trans
      (M.map_comp (.full_ι _) hV)
  · exact ((M.map_comp hV hG.exact).symm.trans (congrArg _ r.symm)).trans
      (M.map_comp hF.exact hW)

end ExactKModel
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
