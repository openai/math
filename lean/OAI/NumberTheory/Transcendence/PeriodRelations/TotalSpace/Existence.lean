module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace
import Mathlib.AlgebraicGeometry.Sites.Representability

/-!
# Total spaces exist

We use local representability applied to the expected functor of points.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace

variable {ι : Type} {X Y Z : Scheme.{0}} (L : ι → X.Line)

@[ext]
structure Point (Y : Scheme.{0}) where
  base : Y ⟶ X
  coord : ι → Y.Raw
  reg (i : ι) : (base.lineMap (L i)).Reg (coord i)

def Point.pull (f : Z ⟶ Y) (p : Point L Y) : Point L Z where
  base := f ≫ p.base
  coord i := f.rawMap (p.coord i)
  reg i := by simpa using (p.reg i).pull f

def points : Scheme.{0}ᵒᵖ ⥤ Type where
  obj Y := Point L Y.unop
  map f := ↾(Point.pull L f.unop)
  map_id Y := by
    apply ConcreteCategory.hom_ext; intro p
    apply Point.ext <;> simp [Point.pull]
  map_comp f g := by
    apply ConcreteCategory.hom_ext; intro p
    apply Point.ext <;> simp [Point.pull]

def pr : points L ⟶ yoneda.obj X where
  app _ := ↾Point.base
  naturality _ _ _ := by rfl

local notation "J" => Scheme.zariskiTopology

lemma exists_open {S : Sieve Y} (h : S ∈ J Y) (y : Y) :
    ∃ (Z : Scheme.{0}) (f : Z ⟶ Y), IsOpenImmersion f ∧ S f ∧ y ∈ Set.range f := by
  obtain ⟨𝒰, hle⟩ := Scheme.mem_grothendieckTopology_iff.mp h
  obtain ⟨i, z, hz⟩ := 𝒰.exists_eq y
  exact ⟨_, 𝒰.f i, inferInstance, hle _ _ (.mk i), z, hz⟩

lemma glue_raw {S : Sieve Y} (h : S ∈ J Y)
    (s : ∀ {V} (f : V ⟶ Y), S f → V.Raw)
    (hc : ∀ {V W} (f : V ⟶ Y) (g : W ⟶ Y) (hf : S f) (hg : S g),
      (pullback.fst f g).rawMap (s f hf) = (pullback.snd f g).rawMap (s g hg)) :
    ∃! t : Y.Raw, ∀ {V} (f : V ⟶ Y) (hf : S f), f.rawMap t = s f hf := by
  have localValue (y : Y) : ∃ t : Y.Raw, ∀ {V} (f : V ⟶ Y) (hf : S f) (v : V), f v = y →
      f.rawMap t v = s f hf v := by
    obtain ⟨W, g, hopen, hg, w, hw⟩ := exists_open h y
    obtain ⟨t, ht⟩ := g.rawMap_surjective (s g hg)
    refine ⟨t, fun {V} f hf v hv => ?_⟩
    obtain ⟨p, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback v w (hv.trans hw.symm)
    apply ((pullback.fst f g).bijective_mapOs p).injective
    rw [← Scheme.Hom.rawMap_apply, ← Scheme.Hom.rawMap_apply, hc f g hf hg,
      ← ht, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  choose t ht using localValue
  refine ⟨fun y => t y y, fun {V} f hf => ?_, ?_⟩
  · funext v
    exact ht _ f hf v rfl
  · intro t' ht'
    funext y
    obtain ⟨V, f, hopen, hf, v, rfl⟩ := exists_open h y
    apply (f.bijective_mapOs v).injective
    rw [← Scheme.Hom.rawMap_apply, ht' f hf]
    exact (ht _ f hf v rfl).symm

lemma sheaf_points : Presheaf.IsSheaf J (points L) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro Y S h a ha
  have hX : Presieve.IsSheaf J (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨b, hb, ub⟩ := hX S h _ (ha.map (pr L))
  change Y ⟶ X at b
  change ∀ {V} (f : V ⟶ Y) (hf : S f), f ≫ b = Point.base (a f hf) at hb

  have glue (i : ι) := glue_raw h (fun f hf => Point.coord (a f hf) i)
    fun f g hf hg => congrArg (fun p => Point.coord p i)
      (ha _ _ hf hg (pullback.condition (f := f) (g := g)))
  choose t ht ut using glue

  have reg (i : ι) : (b.lineMap (L i)).Reg (t i) := by
    intro y
    obtain ⟨V, f, hopen, hf, v, rfl⟩ := exists_open h y
    apply (LineBundle.regAt_pull_iff f v).mp
    rw [ht i f hf, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hb f hf]
    exact Point.reg (a f hf) i v

  refine ⟨(⟨b, t, reg⟩ : Point L Y), ?_, ?_⟩
  · intro V f hf
    apply Point.ext
    · exact hb f hf
    · funext i
      exact ht i f hf
  · intro p hp
    apply Point.ext
    · apply ub
      intro V f hf
      exact congrArg Point.base (hp f hf)
    · funext i
      apply ut
      intro V f hf
      exact congrArg (fun p => Point.coord p i) (hp f hf)

section
variable (f : Y ⟶ X) (T : Tot (fun i => f.lineMap (L i)))

def chart : yoneda.obj T.space ⟶ points L :=
  yonedaEquiv.symm (show Point L T.space from
    ⟨T.π ≫ f, T.coord, fun i => by simpa using T.reg i⟩)

lemma exists_lift (g : Z ⟶ Y) (p : Point L Z) (h : g ≫ f = p.base) :
    ∃ t : Z ⟶ T.space, t ≫ T.π = g ∧ (chart L f T).app (op Z) t = p := by
  obtain ⟨t, ht, ht'⟩ := T.universal g p.coord fun i => by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h]
    exact p.reg i
  refine ⟨t, ht, ?_⟩
  apply Point.ext
  · change t ≫ T.π ≫ f = _
    rw [← Category.assoc, ht, h]
  · exact funext ht'

lemma square : IsPullback (yoneda.map T.π) (chart L f T) (yoneda.map f) (pr L) := by
  refine .of_forall_isPullback_app fun Z => (Types.isPullback_iff ..).mpr ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro t
    exact Category.assoc t T.π f
  · rintro t t' ⟨hπ, hc⟩
    exact T.hom_ext hπ fun i => congrArg (fun p => Point.coord p i) hc
  · exact fun g p h => exists_lift L f T g p h

lemma open_chart [IsOpenImmersion f] : IsOpenImmersion.presheaf (chart L f T) :=
  have : (IsOpenImmersion.presheaf.{0}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  MorphismProperty.of_isPullback (square ..) (MorphismProperty.relative_map inferInstance)
end

lemma local_surj (U : X → X.Opens) (hu : ∀ x, x ∈ U x)
    (T : ∀ x, Tot (fun i => (U x).ι.lineMap (L i))) :
    Presheaf.IsLocallySurjective J (Sigma.desc fun x => chart L _ (T x)) := by
  constructor
  intro Y p
  change Point L Y at p
  apply Scheme.mem_grothendieckTopology_iff.mpr
  let V (x : X) := p.base ⁻¹ᵁ U x
  have hv : TopologicalSpace.IsOpenCover V := by
    apply top_unique
    intro y _
    exact (le_iSup V (p.base y)) (hu _)
  refine ⟨Y.openCoverOfIsOpenCover V hv, ?_⟩
  rintro Z _ ⟨x⟩
  obtain ⟨t, -, ht⟩ := exists_lift L _ (T x) (p.base ∣_ U x)
    (Point.pull L (V x).ι p) (isPullback_morphismRestrict p.base (U x)).w
  refine ⟨(Sigma.ι (fun x => yoneda.obj (T x).space) x).app _ t, ?_⟩
  erw [← NatTrans.comp_app_apply, Sigma.ι_comp_desc]
  exact ht

lemma representable [Finite ι] : (points L).IsRepresentable := by
  choose U hu he using Tot.exists_frames L
  choose v hv using he
  let T (x : X) := Tot.ofFrames _ (hv x)
  have := local_surj L U hu T
  exact Scheme.LocalRepresentability.isRepresentable
    (F := ⟨points L, sheaf_points L⟩)
    (f := fun x => chart L _ (T x)) (fun x => open_chart L _ (T x))

lemma toTot (e : (points L).RepresentableBy Y) : Nonempty (Tot L) := by
  let u : Point L Y := e.homEquiv (𝟙 Y)
  refine ⟨⟨Y, u.base, u.coord, u.reg, ?_, ?_⟩⟩
  · intro Z f s hs
    obtain ⟨g, hg⟩ := e.homEquiv.surjective (⟨f, s, hs⟩ : Point L Z)
    rw [e.homEquiv_eq] at hg
    exact ⟨g, congrArg Point.base hg, congrFun (congrArg Point.coord hg)⟩
  · intro Z f g hb hc
    apply e.homEquiv.injective
    rw [e.homEquiv_eq f, e.homEquiv_eq g]
    apply Point.ext
    · exact hb
    · exact funext hc

public theorem assemblyStepTotExists : TotalSpaceExists := by
  intro ι h X L
  have := representable L
  exact toTot L (points L).representableBy

end OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace
