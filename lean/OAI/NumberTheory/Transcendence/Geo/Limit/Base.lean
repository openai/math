module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Defs
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Filtered.Final

/-! # Good towers: reindexing, cartesian change, morphism descent -/

@[expose] public section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I J : Type u} [Preorder I] [Preorder J] [OrderTop I] [OrderTop J]

variable (X : Tower I)

lemma limiting_reindex_iff [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Limiting ↔ X.Limiting := by
  let r' : Stage J → Stage I := fun j => ⟨r j, hne _ j.2⟩
  have hm : Monotone r' := fun _ _ h => hr h
  have : hm.functor.Final := by
    refine hm.final_functor_iff.mpr fun i => ?_
    obtain ⟨j, hj, h⟩ := hcf i i.2
    exact ⟨⟨j, hj⟩, h⟩
  let e : X.obj (r ⊤) ≅ X.obj ⊤ := {
    hom := X.map ht.ge
    inv := X.map le_top
    hom_inv_id := by simp
    inv_hom_id := by simp
  }
  let ie : (X.reindex r hr).cone ≅ X.cone.whisker hm.functor.op :=
    Cone.ext e (fun _ => (X.map_comp ..).symm)
  unfold Limiting
  exact ((IsLimit.equivIsoLimit ie).trans
    (Functor.Initial.isLimitWhiskerEquiv _ _)).nonempty_congr

lemma good_reindex [X.Good] [Stages J]
    (r : J → I) (hr : Monotone r) (ht : r ⊤ = ⊤) (hne : ∀ j, j ≠ ⊤ → r j ≠ ⊤)
    (hcf : ∀ i, i ≠ ⊤ → ∃ j ≠ ⊤, i ≤ r j) :
    (X.reindex r hr).Good where
  qc j := Good.qc (X := X) (r j)
  qs j := Good.qs (X := X) (r j)
  affine h := Good.affine (X := X) (hr h)
  limiting := (X.limiting_reindex_iff r hr ht hne hcf).mpr X.limiting

section

variable {i : I}

/-- Tail of indices including apex. -/
@[ext] structure After (hi : i ≠ ⊤) where
  val : I
  le : i ≤ val

namespace After
variable {hi : i ≠ ⊤}

instance : Preorder (After hi) := .lift val

lemma le_iff {a b : After hi} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

lemma mono : Monotone (val (hi := hi)) := fun _ _ h => h

instance : OrderTop (After hi) where
  top := ⟨⊤, le_top⟩
  le_top _ := le_iff.mpr le_top

instance : OrderBot (After hi) where
  bot := ⟨i, le_rfl⟩
  bot_le a := a.le

@[simp] lemma val_top : (⊤ : After hi).val = ⊤ := rfl
@[simp] lemma val_bot : (⊥ : After hi).val = i := rfl

@[simp] lemma val_eq_top {a : After hi} : a.val = ⊤ ↔ a = ⊤ :=
  ⟨fun h => After.ext h, fun h => congrArg val h⟩

lemma ne {a : After hi} (ha : a ≠ ⊤) : a.val ≠ ⊤ := fun h => ha (After.ext h)

lemma bot_ne : (⊥ : After hi) ≠ ⊤ := fun h => hi (congrArg val h)

variable [Stages I]

instance : Stages (After hi) := by
  refine .of _ ⟨⊥, bot_ne⟩ fun a ha b hb => ?_
  obtain ⟨c, hc, hac, hbc⟩ := exists_stage_ge_ge (ne ha) (ne hb)
  exact ⟨⟨c, a.le.trans hac⟩, fun h => hc (congrArg val h), hac, hbc⟩

lemma cofinal (j : I) (hj : j ≠ ⊤) : ∃ a : After hi, a ≠ ⊤ ∧ j ≤ a.val := by
  obtain ⟨c, hc, hic, hjc⟩ := exists_stage_ge_ge hi hj
  exact ⟨⟨c, hic⟩, fun h => hc (congrArg val h), hjc⟩

end After

lemma eventually_after [Stages I] (hi : i ≠ ⊤) {p : I → Prop} :
    (∀ᶠ j in stages I, p j) ↔ (∀ᶠ a in stages (After hi), p a.val) := by
  rw [eventually_stages, eventually_stages]
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨a, ha, hja⟩ := After.cofinal (hi := hi) j hj
    exact ⟨a, ha, fun _ hab => h _ (hja.trans hab)⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a.val, After.ne ha, fun j haj => h ⟨j, a.le.trans haj⟩ haj⟩

/-- Restrict to a tail. -/
@[implicit_reducible] def after (hi : i ≠ ⊤) : Tower (After hi) :=
  X.reindex After.val After.mono

@[simp] lemma after_obj (hi : i ≠ ⊤) (a : After hi) :
    (X.after hi).obj a = X.obj a.val := rfl

@[simp] lemma after_map (hi : i ≠ ⊤) {a b : After hi} (h : a ≤ b) :
    (X.after hi).map h = X.map (After.mono h) := rfl

instance [Stages I] [X.Good] (hi : i ≠ ⊤) : (X.after hi).Good :=
  X.good_reindex _ _ rfl (fun _ => After.ne) After.cofinal

variable {X} {Y : Tower I} {f : ∀ j, X.obj j ⟶ Y.obj j}

lemma Natural.after (hf : X.Natural Y f) (hi : i ≠ ⊤) :
    (X.after hi).Natural (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

lemma Cartesian.after (hf : X.Cartesian Y f) (hi : i ≠ ⊤) :
    (X.after hi).Cartesian (Y.after hi) (fun a => f a.val) :=
  hf.reindex _ _

end

section
variable {X}

lemma Limiting.exists_lift (hx : X.Limiting) {W : Scheme.{u}}
    (a : ∀ i : Stage I, W ⟶ X.obj i)
    (ha : ∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) :
    ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i := by
  let c : Cone X.diagram := {
    pt := W
    π := {
      app := fun i => a i.unop
      naturality := fun _ _ _ => (Category.id_comp _).trans (ha ..).symm
    }
  }
  obtain ⟨l⟩ := hx
  exact ⟨l.lift c, fun i => l.fac c (.op i)⟩

lemma Limiting.hom_ext (hx : X.Limiting) {W : Scheme.{u}} {f g : W ⟶ X.obj ⊤}
    (h : ∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) :
    f = g :=
  (Classical.choice hx).hom_ext fun i => h i.unop

lemma Limiting.mk
    (lift : ∀ (W : Scheme.{u}) (a : ∀ i : Stage I, W ⟶ X.obj i),
      (∀ i j : Stage I, ∀ h : i.val ≤ j.val, a j ≫ X.map h = a i) →
      ∃ f : W ⟶ X.obj ⊤, ∀ i, f ≫ X.map le_top = a i)
    (uniq : ∀ (W : Scheme.{u}) (f g : W ⟶ X.obj ⊤),
      (∀ i : Stage I, f ≫ X.map (le_top (a := i.val)) = g ≫ X.map le_top) → f = g) :
    X.Limiting := by
  have hl (c : Cone X.diagram) : ∃ f : c.pt ⟶ X.cone.pt,
      ∀ i, f ≫ X.cone.π.app i = c.π.app i := by
    obtain ⟨f, hf⟩ := lift _ (fun i => c.π.app (.op i)) fun i j h =>
      c.w (homOfLE (show i ≤ j from h)).op
    exact ⟨f, fun i => hf i.unop⟩
  choose f hf using hl
  refine ⟨.mk f hf fun c g hg => uniq _ _ _ fun i => ?_⟩
  exact (hg (.op i)).trans (hf c (.op i)).symm

end

variable [Stages I]

private lemma const_of_le {A : Type*} (a : Stage I → A)
    (h : ∀ i j, i ≤ j → a i = a j) (i j : Stage I) : a i = a j := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact (h _ _ hi).trans (h _ _ hj).symm

section
variable {X} {Y : Tower I} {f : ∀ i, X.obj i ⟶ Y.obj i}

/-- Cartesian change of limit. -/
lemma Cartesian.limiting (hf : X.Cartesian Y f) (hy : Y.Limiting) :
    X.Limiting := by
  let i₀ : Stage I := Classical.ofNonempty
  apply Limiting.mk
  · intro W a ha
    obtain ⟨b, hb⟩ := hy.exists_lift (fun i => a i ≫ f i) (by
      intro i j h
      rw [Category.assoc, ← hf.w h, ← Category.assoc, ha i j])
    choose x hx hx' using fun i => (hf le_top).exists_lift _ _ (hb i).symm
    have eq (i j : Stage I) (h : i.val ≤ j.val) : x i = x j := by
      apply (hf (le_top (a := i.val))).hom_ext
      · rw [hx i, ← ha i j h, ← hx j, Category.assoc, map_comp]
      · rw [hx' i, hx' j]
    exact ⟨x i₀, fun i => by rw [const_of_le x eq i₀ i, hx i]⟩
  · intro W a b h
    apply (hf le_top).hom_ext (h i₀)
    apply hy.hom_ext
    intro i
    rw [Category.assoc, Category.assoc, ← hf.w le_top, ← Category.assoc, ← Category.assoc, h i]

lemma Cartesian.good_of_qcqs (hf : X.Cartesian Y f) [Y.Good]
    (qc : ∀ i, QuasiCompact (f i)) (qs : ∀ i, QuasiSeparated (f i)) :
    X.Good where
  qc i := (quasiCompact_iff_compactSpace (f i)).mp (qc i)
  qs i := quasiSeparatedSpace_of_quasiSeparated (f i)
  affine h := MorphismProperty.of_isPullback (P := @IsAffineHom) (hf h).flip inferInstance
  limiting := hf.limiting Y.limiting

lemma Cartesian.good (hf : X.Cartesian Y f) [Y.Good]
    (hfp : ∀ i, IsFP (f i)) : X.Good :=
  hf.good_of_qcqs (fun _ => inferInstance) fun _ => inferInstance

end

lemma limiting_const (A : Scheme.{u}) : (const I A).Limiting := by
  let i₀ : Stage I := Classical.ofNonempty
  apply Limiting.mk
  · intro W a ha
    have eq : ∀ i j, i ≤ j → (a i : W ⟶ A) = a j :=
      fun i j h => (ha i j h).symm.trans (Category.comp_id _)
    exact ⟨a i₀, fun i => (Category.comp_id _).trans (const_of_le (A := W ⟶ A) a eq i₀ i)⟩
  · intro W f g h
    simpa only [const_obj, const_map, Category.comp_id] using h i₀

instance (A : Scheme.{u}) [CompactSpace A] [QuasiSeparatedSpace A] :
    (const I A).Good where
  qc _ := inferInstanceAs (CompactSpace A)
  qs _ := inferInstanceAs (QuasiSeparatedSpace A)
  affine _ := inferInstanceAs (IsAffineHom (𝟙 A))
  limiting := limiting_const _

section FixedTarget
variable [X.Good] {Y Z : Scheme.{u}} {i : I}

private abbrev afterBase (hi : i ≠ ⊤) (a : X.obj i ⟶ Z) :
    (X.after hi).diagram ⟶ (Functor.const _).obj Z where
  app j := X.map j.unop.val.le ≫ a
  naturality _ _ _ := (X.map_comp_assoc ..).trans (Category.comp_id _).symm

lemma eventually_map_eq (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFiniteType f]
    {a b : X.obj i ⟶ Y} (h : a ≫ f = b ≫ f)
    (e : X.map le_top ≫ a = X.map le_top ≫ b) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, X.map hij ≫ a = X.map hij ≫ b := by
  have ha : X.map (le_refl i) ≫ a ≫ f = a ≫ f := by simp
  obtain ⟨j, g, ej⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    _ (X.afterBase hi (a ≫ f)) f _ (X.after hi).isLimit
    (i := .op ⟨⊥, After.bot_ne⟩) a b ha (ha.trans h) e
  have hij := j.unop.val.le
  change X.map hij ≫ a = X.map hij ≫ b at ej
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  refine ⟨hij.trans hjk, ?_⟩
  rw [← X.map_comp hij hjk, Category.assoc, ej, Category.assoc]

lemma descends_map (hi : i ≠ ⊤)
    (f : Y ⟶ Z) [LocallyOfFinitePresentation f]
    (a : X.obj i ⟶ Z) (b : X.obj ⊤ ⟶ Y) (h : b ≫ f = X.map le_top ≫ a) :
    ∀ᶠ j in stages I, ∃ hij : i ≤ j, ∃ g : X.obj j ⟶ Y,
      X.map le_top ≫ g = b ∧ g ≫ f = X.map hij ≫ a := by
  obtain ⟨j, g, hg, he⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    _ (X.afterBase hi a) f _ (X.after hi).isLimit b (by
      apply NatTrans.ext
      funext k
      exact (X.map_comp_assoc k.unop.val.le le_top a).trans h.symm)
  let g' : X.obj j.unop.val.val ⟶ Y := g
  have hij := j.unop.val.le
  change X.map le_top ≫ g' = b at hg
  change g' ≫ f = X.map hij ≫ a at he
  filter_upwards [eventually_ge_stages (After.ne j.unop.property)] with k hjk
  exact ⟨hij.trans hjk, X.map hjk ≫ g', by rw [map_comp_assoc, hg],
    by rw [Category.assoc, he, map_comp_assoc]⟩

end FixedTarget

section Relative
variable {X} {Y Z : Tower I} {f : ∀ i, Y.obj i ⟶ Z.obj i}
variable {a : ∀ i, X.obj i ⟶ Z.obj i}

lemma Cartesian.eventually_eq (hf : Y.Cartesian Z f) [X.Good]
    (hlft : ∀ i, LocallyOfFiniteType (f i))
    {g g' : ∀ i, X.obj i ⟶ Y.obj i}
    (hg : X.Natural Y g) (hg' : X.Natural Y g')
    (h : ∀ i, g i ≫ f i = g' i ≫ f i)
    (e : g ⊤ = g' ⊤) :
    ∀ᶠ i in stages I, g i = g' i := by
  obtain ⟨i, hi⟩ := exists_stage I
  have ei : X.map le_top ≫ g i = X.map le_top ≫ g' i := by
    rw [hg le_top, hg' le_top, e]
  filter_upwards [X.eventually_map_eq hi (f i) (h i) ei] with j hj
  obtain ⟨hij, hij'⟩ := hj
  exact (hf hij).hom_ext (by rw [← hg hij, ← hg' hij, hij']) (h j)

lemma Cartesian.descends (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ X.map le_top ≫ g = b ≫ Y.map le_top := by
  obtain ⟨i, hi⟩ := exists_stage I
  have e : (b ≫ Y.map le_top) ≫ f i = X.map le_top ≫ a i := by
    rw [Category.assoc, hf.w, ← Category.assoc, h, ha le_top]
  filter_upwards [X.descends_map hi (f i) (a i) _ e] with j hj
  obtain ⟨hij, g, hg, hg'⟩ := hj
  obtain ⟨l, hl, hl'⟩ := (hf hij).exists_lift g _ (hg'.trans (ha hij))
  refine ⟨l, hl', (hf hij).hom_ext ?_ ?_⟩
  · rw [Category.assoc, hl, hg, Category.assoc, map_comp]
  · rw [Category.assoc, hl', ha le_top, Category.assoc, hf.w, ← Category.assoc, h]

omit [Stages I] [OrderTop I] in
lemma Cartesian.extend (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊥ ⟶ Y.obj ⊥) (h : b ≫ f ⊥ = a ⊥) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊥ = b := by
  choose g hg hg' using fun i => (hf bot_le).exists_lift (X.map bot_le ≫ b) (a i)
    (by rw [Category.assoc, h, ha bot_le])
  refine ⟨g, ?_, hg', by simpa using hg ⊥⟩
  intro i j hij
  apply (hf (bot_le (a := i))).hom_ext
  · rw [Category.assoc, hg, map_comp_assoc, Category.assoc, map_comp, hg]
  · rw [Category.assoc, hg', ha hij, Category.assoc, hf.w, ← Category.assoc, hg']

omit [Stages I] in
lemma Cartesian.extend_top (hf : Y.Cartesian Z f) [OrderBot I]
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (hl : ∃ l : X.obj ⊥ ⟶ Y.obj ⊥,
      l ≫ f ⊥ = a ⊥ ∧ X.map le_top ≫ l = b ≫ Y.map le_top) :
    ∃ g, X.Natural Y g ∧ (∀ i, g i ≫ f i = a i) ∧ g ⊤ = b := by
  obtain ⟨l, hl, e⟩ := hl
  obtain ⟨g, hg, hg', he⟩ := hf.extend ha l hl
  exact ⟨g, hg, hg', (hf (le_top (a := ⊥))).hom_ext
    (by rw [← hg le_top, he, e]) ((hg' _).trans h.symm)⟩

lemma Cartesian.descends_natural (hf : Y.Cartesian Z f) [X.Good]
    (hlfp : ∀ i, LocallyOfFinitePresentation (f i))
    (ha : X.Natural Z a) (b : X.obj ⊤ ⟶ Y.obj ⊤)
    (h : b ≫ f ⊤ = a ⊤) :
    ∀ᶠ i in stages I, ∀ hi : i ≠ ⊤,
      ∃ g, (X.after hi).Natural (Y.after hi) g ∧
        (∀ j, g j ≫ f j.val = a j.val) ∧ g ⊤ = b := by
  filter_upwards [hf.descends hlfp ha b h] with i hi' hi
  exact (hf.after hi).extend_top (ha.after hi) b h hi'

end Relative

section Pullback
omit [OrderTop I] [Stages I]

variable {X} {Y S : Tower I}
  {f : ∀ i, X.obj i ⟶ S.obj i} {g : ∀ i, Y.obj i ⟶ S.obj i}

lemma Cartesian.of_isPullback (hf : X.Cartesian S f) (hg : Y.Natural S g)
    {W : Tower I} {a : ∀ i, W.obj i ⟶ X.obj i} {b : ∀ i, W.obj i ⟶ Y.obj i}
    (ha : W.Natural X a) (hb : W.Natural Y b)
    (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i)) :
    W.Cartesian Y b := by
  intro i j h
  refine IsPullback.of_right ?_ (hb h) (sq i)
  rw [ha h, hg h]
  exact (sq j).paste_horiz (hf h)

section
variable (hf : X.Natural S f) (hg : Y.Natural S g)
  {W : I → Scheme.{u}} {a : ∀ i, W i ⟶ X.obj i} {b : ∀ i, W i ⟶ Y.obj i}
  (sq : ∀ i, IsPullback (a i) (b i) (f i) (g i))

include hf hg sq

def pbMap {i j : I} (h : i ≤ j) : W j ⟶ W i :=
  (sq i).lift (a j ≫ X.map h) (b j ≫ Y.map h) (by
    rw [Category.assoc, hf h, (sq j).w_assoc, ← hg h, Category.assoc])

@[reassoc] lemma pbMap_fst {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ a i = a j ≫ X.map h := (sq i).lift_fst ..

@[reassoc] lemma pbMap_snd {i j : I} (h : i ≤ j) :
    pbMap hf hg sq h ≫ b i = b j ≫ Y.map h := (sq i).lift_snd ..

/-- Make a tower of chosen pullbacks. -/
@[implicit_reducible] def ofPullback : Tower I where
  obj := W
  map := pbMap hf hg sq
  map_refl i := by apply (sq i).hom_ext <;> simp [pbMap_fst, pbMap_snd]
  map_comp {i j k} _ _ := by
    apply (sq i).hom_ext
    · rw [Category.assoc, pbMap_fst, pbMap_fst_assoc, map_comp, pbMap_fst]
    · rw [Category.assoc, pbMap_snd, pbMap_snd_assoc, map_comp, pbMap_snd]

lemma ofPullback_fst : (ofPullback hf hg sq).Natural X a :=
  fun _ _ h => pbMap_fst hf hg sq h

lemma ofPullback_snd : (ofPullback hf hg sq).Natural Y b :=
  fun _ _ h => pbMap_snd hf hg sq h

omit hf in
lemma Cartesian.ofPullback (hc : X.Cartesian S f) :
    (ofPullback hc.natural hg sq).Cartesian Y b :=
  hc.of_isPullback hg (ofPullback_fst ..) (ofPullback_snd ..) sq

end

variable (hf : X.Natural S f) (hg : Y.Natural S g)

/-- Tower of pullbacks. -/
@[implicit_reducible] def pb : Tower I :=
  ofPullback hf hg (fun _ => IsPullback.of_hasPullback _ _)

lemma natural_pb_fst : (pb hf hg).Natural X (fun i => pullback.fst (f i) (g i)) :=
  ofPullback_fst ..

lemma natural_pb_snd : (pb hf hg).Natural Y (fun i => pullback.snd (f i) (g i)) :=
  ofPullback_snd ..

lemma Cartesian.pb_fst (hc : Y.Cartesian S g) :
    (pb hf hc.natural).Cartesian X (fun i => pullback.fst (f i) (g i)) :=
  hc.of_isPullback hf (natural_pb_snd ..) (natural_pb_fst ..)
    fun _ => (IsPullback.of_hasPullback _ _).flip

lemma Cartesian.pb_snd (hc : X.Cartesian S f) :
    (pb hc.natural hg).Cartesian Y (fun i => pullback.snd (f i) (g i)) :=
  hc.ofPullback ..

end Pullback

omit [OrderTop I] [Stages I] in
lemma cartesian_const {A B : Scheme.{u}} (f : A ⟶ B) :
    (const I A).Cartesian (const I B) (fun _ => f) := by
  intro i j h
  simp only [const_obj, const_map]
  exact .of_horiz_isIso ⟨by simp⟩

omit [OrderTop I] [Stages I] in
lemma natural_bot [OrderBot I] :
    X.Natural (const I (X.obj ⊥)) (fun _ => X.map bot_le) := by
  intro i j h
  simp

end OAI.NumberTheory.Transcendence.Spread.Tower
