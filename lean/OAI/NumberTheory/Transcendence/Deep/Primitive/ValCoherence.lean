module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValSide
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverTower
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.Geo.Topos.SchemeApprox

/-!
# Coherence and continuity of valuation sites

* Local affines and finite presentation for pairs
* Relative approximation for pairs
* `PairTower`: towers of qcqs pairs
* Coherence of the valuation sites on such towers, modulo two inputs:
  `Approximation` (general scheme approximation) and `ValCompactness`
  (a compactness theorem for valuation-site coverings)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Spread

universe u v

variable {X Y Z : PairScheme}

section Square

variable {C : Type*} [Category* C] {U V W T : Arrow C}
variable {f : T ⟶ U} {g : T ⟶ V} {a : U ⟶ W} {b : V ⟶ W}

lemma isPullback_arrow
    (hl : IsPullback f.left g.left a.left b.left)
    (hr : IsPullback f.right g.right a.right b.right) :
    IsPullback f g a b := by
  refine .mk' (Arrow.hom_ext _ _ hl.w hr.w) ?_ ?_
  · intro _ _ _ l r
    exact Arrow.hom_ext _ _
      (hl.hom_ext (congrArg Arrow.Hom.left l) (congrArg Arrow.Hom.left r))
      (hr.hom_ext (congrArg Arrow.Hom.right l) (congrArg Arrow.Hom.right r))
  · intro S u v h
    obtain ⟨l, lf, lg⟩ := hl.exists_lift u.left v.left (congrArg Arrow.Hom.left h)
    obtain ⟨r, rf, rg⟩ := hr.exists_lift u.right v.right (congrArg Arrow.Hom.right h)
    refine ⟨Arrow.homMk l r (hr.hom_ext ?_ ?_),
      Arrow.hom_ext _ _ lf rf, Arrow.hom_ext _ _ lg rg⟩
    · rw [Category.assoc, Category.assoc, rf, ← Arrow.w f, ← Category.assoc, lf, Arrow.w]
    · rw [Category.assoc, Category.assoc, rg, ← Arrow.w g, ← Category.assoc, lg, Arrow.w]

lemma isPullback_arrow_iff [HasPullbacks C] :
    IsPullback f g a b ↔
    IsPullback f.left g.left a.left b.left ∧ IsPullback f.right g.right a.right b.right :=
  ⟨fun h => ⟨h.map Arrow.leftFunc, h.map Arrow.rightFunc⟩,
    fun h => isPullback_arrow h.1 h.2⟩

end Square

/-- Both members of the pair are qcqs. -/
structure PairQCQS (X : PairScheme) : Prop where
  qc_left : CompactSpace X.left
  qs_left : QuasiSeparatedSpace X.left
  qc_right : CompactSpace X.right
  qs_right : QuasiSeparatedSpace X.right

lemma PairQCQS.of_instances (X : PairScheme)
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [CompactSpace X.right] [QuasiSeparatedSpace X.right] : PairQCQS X :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Both members of the pair are affine. -/
structure PairAffine (X : PairScheme) : Prop where
  left : IsAffine X.left
  right : IsAffine X.right

lemma PairAffine.of_instances (X : PairScheme)
    [IsAffine X.left] [IsAffine X.right] : PairAffine X :=
  ⟨inferInstance, inferInstance⟩

lemma PairAffine.qcqs (h : PairAffine X) : PairQCQS X := by
  obtain ⟨_, _⟩ := h
  exact .of_instances X

/-- Pair morphisms with both components finitely presented. -/
def pairFP : MorphismProperty PairScheme :=
  MorphismProperty.inverseImage (@IsFP) Arrow.leftFunc ⊓
    MorphismProperty.inverseImage (@IsFP) Arrow.rightFunc

lemma pairFP_iff (f : X ⟶ Y) : pairFP f ↔ IsFP f.left ∧ IsFP f.right := Iff.rfl

instance : pairFP.IsMultiplicative where
  id_mem X := by
    rw [pairFP_iff]
    change IsFP (𝟙 X.left) ∧ IsFP (𝟙 X.right)
    exact ⟨inferInstance, inferInstance⟩
  comp_mem f g hf hg := by
    rw [pairFP_iff] at *
    let : IsFP f.left := hf.1
    let : IsFP g.left := hg.1
    let : IsFP f.right := hf.2
    let : IsFP g.right := hg.2
    exact ⟨inferInstanceAs (IsFP (f.left ≫ g.left)),
      inferInstanceAs (IsFP (f.right ≫ g.right))⟩

instance : pairFP.HasOfPostcompProperty pairFP where
  of_postcomp _ _ hg h :=
    let Q : MorphismProperty Scheme := @IsFP
    ⟨Q.of_postcomp _ _ hg.1 h.1, Q.of_postcomp _ _ hg.2 h.2⟩

instance : pairFP.IsStableUnderBaseChange where
  of_isPullback h p :=
    ⟨MorphismProperty.of_isPullback (P := @IsFP) (h.map Arrow.leftFunc) p.1,
     MorphismProperty.of_isPullback (P := @IsFP) (h.map Arrow.rightFunc) p.2⟩

lemma pairFP_le : pairFP ≤ pairLFP :=
  fun _ _ _ h => ⟨h.1.toLocallyOfFinitePresentation, h.2.toLocallyOfFinitePresentation⟩

lemma pairFP_iff_of_qcqs (f : X ⟶ Y) (hx : PairQCQS X) (hy : PairQCQS Y) :
    pairFP f ↔ pairLFP f := by
  refine ⟨pairFP_le _, fun h => ?_⟩
  rcases hx with ⟨_, _, _, _⟩
  rcases hy with ⟨_, _, _, _⟩
  rcases (pairLFP_iff f).mp h with ⟨_, _⟩
  exact (pairFP_iff f).mpr ⟨{}, {}⟩

lemma PairQCQS.of_fp (hy : PairQCQS Y) {f : X ⟶ Y} (p : pairFP f) : PairQCQS X := by
  rcases hy with ⟨_, _, _, _⟩
  rcases (pairFP_iff f).mp p with ⟨_, _⟩
  exact ⟨(quasiCompact_iff_compactSpace f.left).mp inferInstance,
    quasiSeparatedSpace_of_quasiSeparated f.left,
    (quasiCompact_iff_compactSpace f.right).mp inferInstance,
    quasiSeparatedSpace_of_quasiSeparated f.right⟩

private lemma affine_neighborhood_aux {A : Type} [CommRing A] [IsLocalRing A]
    {Y : Scheme} (f : Sp A ⟶ Y) :
    ∃ (U : Scheme) (i : U ⟶ Y) (g : Sp A ⟶ U),
      IsAffine U ∧ IsOpenImmersion i ∧ g ≫ i = f := by
  let p : Y.pt A := ⟨f⟩
  obtain ⟨i, h⟩ := Y.affineCover.exists_eq p.support
  exact ⟨_, Y.affineCover.f i, _, inferInstance, inferInstance,
    congrArg Scheme.pt.hom (p.pt_lift _ h)⟩

lemma ValPair.affine_neighborhood (w : ValPair) (p : w.arrow ⟶ X) :
    ∃ (U : PairScheme) (i : U ⟶ X) (q : w.arrow ⟶ U),
      PairAffine U ∧ IsOpenImmersion i.left ∧ IsOpenImmersion i.right ∧ q ≫ i = p := by
  obtain ⟨R, r, b, hR, hr, hb⟩ := affine_neighborhood_aux (A := w.small) p.right
  have e : p.left ≫ X.hom = (w.arrow.hom ≫ b) ≫ r := by
    erw [Arrow.w, Category.assoc, hb]
  obtain ⟨L, l, a, hL, hl, ha⟩ := affine_neighborhood_aux (A := w.large) (pullback.lift _ _ e)
  refine ⟨Arrow.mk (l ≫ pullback.snd ..),
    Arrow.homMk (l ≫ pullback.fst ..) r ?_,
    Arrow.homMk a b ?_, ⟨hL, hR⟩,
    (inferInstance : IsOpenImmersion (l ≫ pullback.fst ..)), hr,
    Arrow.hom_ext _ _ ?_ hb⟩
  · change (l ≫ _) ≫ _ = (l ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, pullback.condition]
  · change a ≫ l ≫ _ = _
    erw [← Category.assoc, ha, pullback.lift_snd]
  · change a ≫ l ≫ _ = _
    erw [← Category.assoc, ha, pullback.lift_fst]

lemma PairQCQS.denseCharts (hx : PairQCQS X) :
    OverSite.DenseCharts pairLFP ValPair.arrow pairFP X := by
  intro U p x
  obtain ⟨V, i, g, hv, hl, hr, h⟩ := p.idx.affine_neighborhood x.hom
  have hi : pairLFP i := (pairLFP_iff i).mpr ⟨inferInstance, inferInstance⟩
  have prop := pairLFP.comp_mem i U.hom hi U.prop
  exact ⟨⟨V, i ≫ U.hom, prop⟩, ⟨i, rfl⟩,
    ⟨g, by change g ≫ i ≫ _ = _; rw [← Category.assoc, h, x.fac]⟩,
    (pairFP_iff_of_qcqs (i ≫ U.hom) hv.qcqs hx).mpr prop, OverPoint.Lift.ext h⟩

/-- A tower of pairs. -/
structure PairTower (I : Type) [Preorder I] where
  obj : I → PairScheme
  map : ∀ {i j : I}, i ≤ j → (obj j ⟶ obj i)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (h : i ≤ j) (e : j ≤ k) : map e ≫ map h = map (h.trans e)

variable {I : Type} [Preorder I]

namespace PairTower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (T : PairTower I)

@[implicit_reducible]
def left : Tower I where
  obj i := (T.obj i).left
  map h := (T.map h).left
  map_refl i := congrArg Arrow.Hom.left (T.map_refl i)
  map_comp h e := congrArg Arrow.Hom.left (T.map_comp h e)

lemma left_obj (i : I) : T.left.obj i = (T.obj i).left := rfl

lemma left_map {i j : I} (h : i ≤ j) : T.left.map h = (T.map h).left := rfl

@[implicit_reducible]
def right : Tower I where
  obj i := (T.obj i).right
  map h := (T.map h).right
  map_refl i := congrArg Arrow.Hom.right (T.map_refl i)
  map_comp h e := congrArg Arrow.Hom.right (T.map_comp h e)

lemma right_obj (i : I) : T.right.obj i = (T.obj i).right := rfl

lemma right_map {i j : I} (h : i ≤ j) : T.right.map h = (T.map h).right := rfl

lemma natural : T.left.Natural T.right (fun i => (T.obj i).hom) :=
  fun _ _ h => Arrow.w (T.map h)

/-- Build a tower of pairs from two towers and a natural transformation. -/
@[implicit_reducible]
def ofNatural (L R : Tower I) {f : ∀ i, L.obj i ⟶ R.obj i}
    (h : L.Natural R f) : PairTower I where
  obj i := Arrow.mk (f i)
  map e := Arrow.homMk _ _ (h e)
  map_refl i := Arrow.hom_ext _ _ (L.map_refl i) (R.map_refl i)
  map_comp _ _ := Arrow.hom_ext _ _ (L.map_comp ..) (R.map_comp ..)

lemma ofNatural_left (L R : Tower I) {f : ∀ i, L.obj i ⟶ R.obj i}
    (h : L.Natural R f) : (ofNatural L R h).left = L := rfl

lemma ofNatural_right (L R : Tower I) {f : ∀ i, L.obj i ⟶ R.obj i}
    (h : L.Natural R f) : (ofNatural L R h).right = R := rfl

variable [OrderTop I]

abbrev diagram : (Stage I)ᵒᵖ ⥤ PairScheme where
  obj i := T.obj i.unop
  map f := T.map (leOfHom f.unop)
  map_id _ := T.map_refl _
  map_comp _ _ := (T.map_comp ..).symm

abbrev cone : Cone T.diagram where
  pt := T.obj ⊤
  π := {
    app := fun _ => T.map le_top
    naturality := fun _ _ _ => (Category.id_comp _).trans (T.map_comp ..).symm
  }

abbrev over : OverTower pairLFP ValPair.arrow T.diagram := OverTower.ofCone _ _ T.cone

abbrev sites : SiteTower (Stage I) where
  obj i := ValSite (T.obj i)
  tip := ValSite (T.obj ⊤)
  step h := ValSite.map (T.map h)
  proj _ := ValSite.map (T.map le_top)
  step_refl := T.over.tower.step_refl
  step_trans := T.over.tower.step_trans
  step_proj := T.over.tower.step_proj

class Good : Prop where
  left : T.left.Good
  right : T.right.Good

attribute [instance] Good.left Good.right

lemma good_iff : T.Good ↔ T.left.Good ∧ T.right.Good :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, fun h => ⟨h.1, h.2⟩⟩

instance (L R : Tower I) [L.Good] [R.Good] {f : ∀ i, L.obj i ⟶ R.obj i}
    (h : L.Natural R f) : (ofNatural L R h).Good := by
  rw [good_iff, ofNatural_left, ofNatural_right]
  exact ⟨inferInstance, inferInstance⟩

lemma qcqs [T.Good] (i : I) : PairQCQS (T.obj i) :=
  ⟨Tower.Good.qc (X := T.left) i, Tower.Good.qs (X := T.left) i,
    Tower.Good.qc (X := T.right) i, Tower.Good.qs (X := T.right) i⟩

open Tower (After)

@[implicit_reducible]
def after {i : I} (hi : i ≠ ⊤) : PairTower (After hi) where
  obj j := T.obj j.val
  map h := T.map (Tower.After.mono h)
  map_refl _ := T.map_refl _
  map_comp _ _ := T.map_comp _ _

instance [Stages I] [T.Good] {i : I} (hi : i ≠ ⊤) : (T.after hi).Good where
  left := show (T.left.after hi).Good from inferInstance
  right := show (T.right.after hi).Good from inferInstance

omit [OrderTop I] in
def Cartesian (S : PairTower I) (f : ∀ i, T.obj i ⟶ S.obj i) : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j), IsPullback (T.map h) (f j) (f i) (S.map h)

namespace Cartesian
variable {T} {S : PairTower I} {f : ∀ i, T.obj i ⟶ S.obj i}

omit [OrderTop I] in
lemma left (hf : T.Cartesian S f) :
    T.left.Cartesian S.left (fun i => (f i).left) :=
  fun _ _ h => (hf h).map Arrow.leftFunc

omit [OrderTop I] in
lemma right (hf : T.Cartesian S f) :
    T.right.Cartesian S.right (fun i => (f i).right) :=
  fun _ _ h => (hf h).map Arrow.rightFunc

lemma good_fp [Stages I] [S.Good] (hf : T.Cartesian S f)
    (fp : ∀ i, pairFP (f i)) : T.Good where
  left := hf.left.good (fun i => (fp i).1)
  right := hf.right.good (fun i => (fp i).2)

end Cartesian

section PB
variable {a : ∀ i, T.obj i ⟶ Y}
variable (x : X ⟶ Y) (ha : ∀ ⦃i j⦄ (h : i ≤ j), T.map h ≫ a i = a j)

section
omit [OrderTop I]

def pbMap {i j} (h : i ≤ j) : pullback x (a j) ⟶ pullback x (a i) :=
  pullback.lift (pullback.fst ..) (pullback.snd .. ≫ T.map h)
    (by rw [pullback.condition, Category.assoc, ha])

@[reassoc]
lemma pbMap_fst {i j} (h : i ≤ j) :
    T.pbMap x ha h ≫ pullback.fst .. = pullback.fst .. :=
  pullback.lift_fst ..

@[reassoc]
lemma pbMap_snd {i j} (h : i ≤ j) :
    T.pbMap x ha h ≫ pullback.snd .. = pullback.snd .. ≫ T.map h :=
  pullback.lift_snd ..

/-- Pullback tower by a fixed pair. -/
@[implicit_reducible]
def pb : PairTower I where
  obj i := pullback x (a i)
  map h := T.pbMap x ha h
  map_refl i := by
    apply pullback.hom_ext <;> simp [pbMap_fst, pbMap_snd]
  map_comp _ _ := by
    apply pullback.hom_ext <;> simp [pbMap_fst, pbMap_snd, pbMap_snd_assoc]

lemma cartesian_pb :
    (T.pb x ha).Cartesian T (fun i => pullback.snd x (a i)) := by
  intro i j h
  apply IsPullback.of_right _ (T.pbMap_snd x ha h) (IsPullback.of_hasPullback ..)
  rw [pbMap_fst, ha]
  exact .of_hasPullback ..

end

lemma good_pb [Stages I] [T.Good] (hx : PairQCQS X) (hy : PairQCQS Y) :
    (T.pb x ha).Good := by
  rcases hx with ⟨_, _, _, _⟩
  rcases hy with ⟨_, _, _, _⟩
  have hl i := (IsPullback.of_hasPullback x (a i)).map Arrow.leftFunc
  have hr i := (IsPullback.of_hasPullback x (a i)).map Arrow.rightFunc
  exact
    { left := (T.cartesian_pb x ha).left.good_of_qcqs
        (fun i => MorphismProperty.of_isPullback (P := @QuasiCompact)
          (hl i) (show QuasiCompact x.left from inferInstance))
        (fun i => MorphismProperty.of_isPullback (P := @QuasiSeparated)
          (hl i) (show QuasiSeparated x.left from inferInstance))
      right := (T.cartesian_pb x ha).right.good_of_qcqs
        (fun i => MorphismProperty.of_isPullback (P := @QuasiCompact)
          (hr i) (show QuasiCompact x.right from inferInstance))
        (fun i => MorphismProperty.of_isPullback (P := @QuasiSeparated)
          (hr i) (show QuasiSeparated x.right from inferInstance)) }

end PB

/-! ## Approximation -/

open Filter

variable [Stages I] [T.Good]

def Descends (w : X ⟶ T.obj ⊤) (i : I) : Prop :=
  ∃ (Y : PairScheme) (v : Y ⟶ T.obj i) (g : X ⟶ Y),
    pairFP v ∧ IsPullback g w v (T.map le_top)

lemma descends_of_cartesian
    {L R : Tower I}
    {l : ∀ i, L.obj i ⟶ T.left.obj i} {r : ∀ i, R.obj i ⟶ T.right.obj i}
    (hl : L.Cartesian T.left l) (hr : R.Cartesian T.right r)
    (pl : ∀ i, IsFP (l i)) (pr : ∀ i, IsFP (r i))
    (f : L.obj ⊤ ⟶ R.obj ⊤) (hf : l ⊤ ≫ (T.obj ⊤).hom = f ≫ r ⊤) :
    ∀ᶠ i in stages I, T.Descends (X := Arrow.mk f) (Arrow.homMk _ _ hf) i := by
  have := hl.good pl
  filter_upwards [hr.descends (fun _ => inferInstance)
    (hl.natural.comp T.natural) f hf.symm] with i hi
  obtain ⟨g, hg, e⟩ := hi
  exact ⟨Arrow.mk g, Arrow.homMk _ _ hg.symm, Arrow.homMk _ _ e,
    ⟨pl i, pr i⟩, isPullback_arrow (hl le_top) (hr le_top)⟩

variable [Approximation.{0}]

lemma descends_mk {L R : Scheme}
    (l : L ⟶ T.left.obj ⊤) [IsFP l] (r : R ⟶ T.right.obj ⊤) [IsFP r]
    (f : L ⟶ R) (hf : l ≫ (T.obj ⊤).hom = f ≫ r) :
    ∀ᶠ i in stages I, T.Descends (X := Arrow.mk f) (Arrow.homMk _ _ hf) i := by
  obtain ⟨i, hi, L', l', hl, pl, e⟩ := T.left.exists_tower_fp l
  cases e
  obtain ⟨j, hj, R', r', hr, pr, e⟩ := (T.after hi).right.exists_tower_fp r
  cases e
  rw [Tower.eventually_after hi, Tower.eventually_after hj]
  exact ((T.after hi).after hj).descends_of_cartesian
    (hl.after hj) hr (fun k => pl k.val) pr f hf

/-- Approximation for pairs. -/
theorem descends (w : X ⟶ T.obj ⊤) (hw : pairFP w) :
    ∀ᶠ i in stages I, T.Descends w i :=
  @descends_mk _ _ T _ _ _ _ _ _ w.left hw.1 w.right hw.2 _ (Arrow.w w)

theorem descends_square_stage {i : I} (hi : i ≠ ⊤) {U W : PairScheme}
    (u : U ⟶ T.obj i) (hu : pairFP u)
    (w : W ⟶ T.obj ⊤) (hw : pairFP w)
    (f : W ⟶ U) (hf : f ≫ u = w ≫ T.map le_top) :
    ∀ᶠ j in stages I, ∃ (h : i ≤ j)
      (V : PairScheme) (v : V ⟶ T.obj j) (g : W ⟶ V) (b : V ⟶ U),
      pairFP v ∧ IsPullback g w v (T.map le_top) ∧ b ≫ u = v ≫ T.map h ∧ g ≫ b = f := by
  let S := T.after hi
  let a : ∀ j, S.obj j ⟶ T.obj i := fun j => T.map j.le
  have ha : ∀ ⦃j k⦄ (h : j ≤ k), S.map h ≫ a j = a k := fun _ _ _ => T.map_comp ..
  let P := S.pb u ha
  have cart := S.cartesian_pb u ha
  have ps (j) : pairFP (pullback.snd u (a j)) :=
    MorphismProperty.pullback_snd _ _ hu
  have : P.Good := cart.good_fp ps
  obtain ⟨l, lf, lw⟩ := (IsPullback.of_hasPullback u (a ⊤)).exists_lift f w hf
  have hl : pairFP l := pairFP.of_postcomp _ _ (ps ⊤) (lw.symm ▸ hw)
  rw [Tower.eventually_after hi]
  filter_upwards [P.descends l hl] with j hj
  obtain ⟨V, v, g, hv, h⟩ := hj
  refine ⟨j.le, V, v ≫ pullback.snd u (a j), g, v ≫ pullback.fst u (a j),
    pairFP.comp_mem _ _ hv (ps j), ?_, ?_, ?_⟩
  · rw [← lw]
    exact h.paste_vert (cart le_top)
  · rw [Category.assoc, pullback.condition, Category.assoc]
  · rw [h.w_assoc]
    exact (congrArg (l ≫ ·) (S.pbMap_fst u ha le_top)).trans lf

theorem approximates :
    OverTower.Approximates T.cone (pairLFP ⊓ pairFP) := by
  intro i U W u w f hu hw hf
  obtain ⟨j, hj, h, V, v, g, b, hv, rest⟩ :=
    (T.descends_square_stage i.2 u hu.2 w hw.2 f hf).exists_stage
  exact ⟨⟨j, hj⟩, h, V, v, g, b, ⟨pairFP_le _ hv, hv⟩, rest⟩

end PairTower

/-- Compactness theorem for coverings of valuation sites. -/
class ValCompactness : Prop where
  compact {X : PairScheme} (h : PairQCQS X) :
    OverSite.CompactCharts pairLFP ValPair.arrow pairFP X
  descend {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (T : PairTower I) [T.Good] : T.over.Descend pairFP

variable [ValCompactness]

lemma PairQCQS.coherent_const (hx : PairQCQS X)
    (J : Type*) [Preorder J] [IsDirectedOrder J] :
    (SiteTower.const J (ValSite X)).Coherent :=
  OverTower.coherent_const J hx.denseCharts (ValCompactness.compact hx)

/-- Commutation with filtered colimits on a valuation site. -/
lemma PairQCQS.cohCompactSite [SiteTower.Continuity.{1,1,u,v,v}] (hx : PairQCQS X) :
    CohCompactSite.{1,u,v} (ValSite X) :=
  SiteTower.Continuity.cohCompactSite (fun J _ _ _ => hx.coherent_const J)

variable [Approximation.{0}] [OrderTop I] [Stages I]

lemma PairTower.coherent (T : PairTower I) [T.Good] :
    T.sites.Coherent :=
  OverTower.coherent_of_cone (c := T.cone) (fun i => (T.qcqs i).denseCharts)
    (T.qcqs ⊤).denseCharts (ValCompactness.compact (T.qcqs ⊤))
    T.approximates (ValCompactness.descend T)

/-- Continuity for towers of valuation sites. -/
theorem PairTower.continuous [SiteTower.Continuity.{1,1,0,u,v}]
    (T : PairTower I) [T.Good] :
    T.sites.IsContinuous.{1,1,0,u,v} :=
  SiteTower.Continuity.continuous T.coherent

end OAI.NumberTheory.Transcendence.Deep
