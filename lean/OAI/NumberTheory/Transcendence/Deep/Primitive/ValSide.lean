module

public import OAI.NumberTheory.Transcendence.Deep.Primitive.ValPair
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Projections to the two schemes of the pair

One chooses one of the two sides `left`, `right`. This gives a projection of
valuation-pair points to ordinary points valued in a local ring. The projections
take pointed charts to pointed charts (of LFP objects) and satisfy a kind of
cofinality, expressing that each pointed chart on the chosen side can be
refined by a valuation-pair pointed chart.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Transcendence.Deep

/-- Choice of one of the schemes in the pair. -/
inductive PairSide
  | left
  | right

namespace PairSide

abbrev proj : PairSide → PairScheme ⥤ Scheme
  | left =>
    { obj := Arrow.left, map := Arrow.Hom.left,
      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  | right =>
    { obj := Arrow.right, map := Arrow.Hom.right,
      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }

abbrev ring (d : PairSide) (p : ValPair) : ValuationSubring p.K :=
  match d with
  | left => p.large
  | right => p.small

variable {X Y : PairScheme}

/-- Point on projection, valued in the corresponding valuation ring. -/
abbrev pt (d : PairSide) {p : ValPair} (f : p.arrow ⟶ X) : (d.proj.obj X).pt (d.ring p) :=
  match d with
  | left => ⟨f.left⟩
  | right => ⟨f.right⟩

lemma pt_comp (d : PairSide) {p : ValPair} (f : p.arrow ⟶ X) (g : X ⟶ Y) :
    d.pt (f ≫ g) = (d.proj.map g).pt (d.pt f) := by cases d <;> rfl

/-- The projection may be refined along an arbitrary LFP map. -/
theorem refine (d : PairSide) {p : ValPair} (x : p.arrow ⟶ X)
    {T : Scheme} (f : T ⟶ d.proj.obj X) [hf : LocallyOfFinitePresentation f]
    (y : T.pt (d.ring p)) (h : f.pt y = d.pt x) :
    ∃ (Y : PairScheme) (z : p.arrow ⟶ Y) (i : Y ⟶ X)
      (g : d.proj.obj Y ⟶ T),
      pairLFP i ∧ z ≫ i = x ∧ g ≫ f = d.proj.map i ∧ g.pt (d.pt z) = y := by
  cases d with
  | left =>
    have h' : y.hom ≫ f = x.left := congrArg Scheme.pt.hom h
    refine ⟨Arrow.mk (f ≫ X.hom),
      Arrow.homMk y.hom x.right ?_, Arrow.homMk f (𝟙 _) ?_, 𝟙 _,
      ⟨hf, (inferInstance : LocallyOfFinitePresentation (𝟙 X.right))⟩,
      Arrow.hom_ext _ _ h' (Category.comp_id _), Category.id_comp _,
      Scheme.pt.ext (Category.comp_id _)⟩
    · change y.hom ≫ f ≫ _ = _
      rw [← Category.assoc, h']
      exact Arrow.w x
    · exact (Category.comp_id _).symm
  | right =>
    have h' : y.hom ≫ f = x.right := congrArg Scheme.pt.hom h
    have e : x.left ≫ X.hom = (p.arrow.hom ≫ y.hom) ≫ f := by
      erw [Category.assoc, h', Arrow.w]
    refine ⟨Arrow.mk (pullback.snd X.hom f),
      Arrow.homMk (pullback.lift _ _ e) y.hom (pullback.lift_snd ..),
      Arrow.homMk (pullback.fst X.hom f) f pullback.condition, 𝟙 _,
      ⟨(inferInstance : LocallyOfFinitePresentation (pullback.fst X.hom f)), hf⟩,
      Arrow.hom_ext _ _ (pullback.lift_fst ..) h', Category.id_comp _,
      Scheme.pt.ext (Category.comp_id _)⟩

variable {U : (ValSite X).Obj} {p : ValPoint X}

/-- Refinement of a chart given a lifting problem on schemes. -/
theorem factor (d : PairSide) (x : (ValSite X).ptOver U p)
    {S T : Scheme} (a : d.proj.obj U.left ⟶ S) (f : T ⟶ S)
    [LocallyOfFinitePresentation f]
    (y : T.pt (d.ring p.idx)) (h : a.pt (d.pt x.hom) = f.pt y) :
    ∃ (V : (ValSite X).Obj) (z : (ValSite X).ptOver V p) (i : V ⟶ U)
      (b : d.proj.obj V.left ⟶ T), (ValSite X).map i p z = x ∧
        d.proj.map i.left ≫ a = b ≫ f ∧ b.pt (d.pt z.hom) = y := by
  let e : (d.pt x.hom).hom ≫ a = y.hom ≫ f := congrArg Scheme.pt.hom h
  obtain ⟨Y, z, i, g, hi, he, he₁, he₂⟩ :=
    d.refine x.hom (pullback.fst a f) ⟨pullback.lift _ _ e⟩
      (Scheme.pt.ext (pullback.lift_fst ..))
  refine ⟨⟨Y, i ≫ U.hom, pairLFP.comp_mem _ _ hi U.prop⟩,
    ⟨z, ?_⟩, ⟨i, rfl⟩, g ≫ pullback.snd _ _, OverPoint.Lift.ext he, ?_, ?_⟩
  · change z ≫ i ≫ U.hom = _
    rw [← Category.assoc, he, x.fac]
  · change d.proj.map i ≫ a = _
    rw [← he₁, Category.assoc, Category.assoc, pullback.condition]
  · change (g ≫ _).pt (d.pt z) = _
    rw [Scheme.pt.pt_comp, he₂]
    exact Scheme.pt.ext (pullback.lift_snd ..)

/-- Two maps to a relatively LFT scheme agreeing at a pair-point on the
specified side agree after refinement. -/
theorem refine_eq (d : PairSide) (x : (ValSite X).ptOver U p)
    {S T : Scheme} (a b : d.proj.obj U.left ⟶ T) (f : T ⟶ S)
    [LocallyOfFiniteType f] (he : a ≫ f = b ≫ f)
    (h : a.pt (d.pt x.hom) = b.pt (d.pt x.hom)) :
    ∃ (V : (ValSite X).Obj) (z : (ValSite X).ptOver V p) (i : V ⟶ U),
      (ValSite X).map i p z = x ∧ d.proj.map i.left ≫ a = d.proj.map i.left ≫ b := by
  have : LocallyOfFinitePresentation (pullback.diagonal f) := by
    have : LocallyOfFinitePresentation (pullback.diagonal f ≫ pullback.fst f f) := by
      rw [pullback.diagonal_fst]; infer_instance
    exact LocallyOfFinitePresentation.of_comp _ (pullback.fst f f)
  have H : (d.pt x.hom).hom ≫ pullback.lift a b he =
      ((d.pt x.hom).hom ≫ a) ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp [pullback.lift_fst]
    · simp [pullback.lift_snd]
      exact congrArg Scheme.pt.hom h.symm
  obtain ⟨V, z, i, g, he', e, _⟩ := d.factor x (pullback.lift a b he) (pullback.diagonal f)
    (a.pt (d.pt x.hom)) (Scheme.pt.ext H)
  refine ⟨V, z, i, he', ?_⟩
  trans g
  · simpa [pullback.lift_fst] using congrArg (· ≫ pullback.fst f f) e
  · simpa [pullback.lift_snd] using congrArg (· ≫ pullback.snd f f) e.symm

lemma pt_res (d : PairSide) {V : (ValSite X).Obj} (x : (ValSite X).ptOver U p)
    (i : U ⟶ V) :
    d.pt ((ValSite X).map i p x).hom = (d.proj.map i.left).pt (d.pt x.hom) :=
  d.pt_comp x.hom i.left

end PairSide

namespace ValSite

abbrev map {X Y : PairScheme} (f : X ⟶ Y) : Geom (ValSite X) (ValSite Y) :=
  { OverSite.map pairLFP ValPair.arrow f with pt := fun p => p.push f }

variable {X Y Z : PairScheme}

@[simp] lemma map_id (X : PairScheme) : map (𝟙 X) = Geom.id _ := OverSite.map_id ..

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) := OverSite.map_comp ..

@[simp] lemma map_pt (f : X ⟶ Y) (p : ValPoint X) : map f p = p.push f := rfl

end ValSite

end OAI.NumberTheory.Transcendence.Deep
