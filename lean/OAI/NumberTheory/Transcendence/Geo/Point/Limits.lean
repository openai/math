module

public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Limits and coproducts in SFT -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.SFT

universe u v
variable {S T : Scheme.{u}} {A B C D : SFT S}


/-! ## Finite limits -/

variable {fst₀ : D ⟶ A} {snd₀ : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

theorem isPullback_of_hom (h : IsPullback fst₀.hom snd₀.hom f.hom g.hom) :
    IsPullback fst₀ snd₀ f g := by
  refine .mk' (Hom.ext h.w) ?_ ?_
  · exact fun _ _ _ hw hw' =>
      Hom.ext <| h.hom_ext (congrArg Hom.hom hw) (congrArg Hom.hom hw')
  · intro E a b hab
    refine ⟨⟨h.lift a.hom b.hom (congrArg Hom.hom hab), ?_⟩, Hom.ext (h.lift_fst ..),
      Hom.ext (h.lift_snd ..)⟩
    rw [← fst₀.over, h.lift_fst_assoc, a.over]

private theorem exists_pb (f : A ⟶ C) (g : B ⟶ C) :
    ∃ (D : SFT S) (a : D ⟶ A) (b : D ⟶ B), IsPullback a.hom b.hom f.hom g.hom := by
  refine ⟨⟨pullback f.hom g.hom, pullback.fst _ _ ≫ A.π⟩,
    ⟨pullback.fst _ _, rfl⟩, ⟨pullback.snd _ _, ?_⟩,
    IsPullback.of_hasPullback _ _⟩
  change pullback.snd _ _ ≫ B.π = pullback.fst _ _ ≫ A.π
  rw [← f.over, ← g.over, pullback.condition_assoc]

instance : HasFiniteLimits (SFT S) := by
  have := (isTerminal S).hasTerminal
  have : ∀ {A B C : SFT S} {f : A ⟶ C} {g : B ⟶ C}, HasLimit (cospan f g) := by
    intro A B C f g
    obtain ⟨_, a, b, h⟩ := exists_pb f g
    exact (isPullback_of_hom h).hasPullback
  have := hasPullbacks_of_hasLimit_cospan (SFT S)
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

instance : PreservesLimitsOfShape WalkingCospan (forget S) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro A B C f g _
  obtain ⟨D, a, b, h⟩ := exists_pb f g
  exact ⟨D, a, b, isPullback_of_hom h, h⟩

theorem isPullback_hom (h : IsPullback fst₀ snd₀ f g) :
    IsPullback fst₀.hom snd₀.hom f.hom g.hom :=
  h.map (forget S)

theorem isPullback_iff :
    IsPullback fst₀ snd₀ f g ↔ IsPullback fst₀.hom snd₀.hom f.hom g.hom :=
  ⟨isPullback_hom, isPullback_of_hom⟩

theorem pullback_hom (f : A ⟶ C) (g : B ⟶ C) :
    IsPullback (pullback.fst f g).hom (pullback.snd f g).hom f.hom g.hom :=
  isPullback_hom (IsPullback.of_hasPullback f g)

instance : ReflectsLimitsOfShape WalkingCospan (forget S) :=
  reflectsLimitsOfShape_of_reflectsIsomorphisms

instance mono_hom (f : A ⟶ C) [Mono f] : Mono f.hom :=
  (forget S).map_mono f

theorem mono_of_hom (f : A ⟶ C) [h : Mono f.hom] : Mono f :=
  (forget S).mono_of_mono_map h

theorem mono_iff (f : A ⟶ C) : Mono f ↔ Mono f.hom :=
  ⟨fun _ => mono_hom f, fun _ => mono_of_hom f⟩

/-- A compatible square above a pullback square is again a pullback. -/
theorem Cart.isPullback
    {A' B' C' D' : SFT T} {fst' : D' ⟶ A'} {snd' : D' ⟶ B'} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    {u : S ⟶ T} {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'} {d : Cart u D D'}
    (h : IsPullback fst' snd' f' g')
    (h₁ : d.Comm a fst₀ fst') (h₂ : d.Comm b snd₀ snd') (h₃ : a.Comm c f f') (h₄ : b.Comm c g g') :
    IsPullback fst₀ snd₀ f g := by
  have hh := h₁.comp h₃
  rw [h.w] at hh
  apply isPullback_of_hom
  refine IsPullback.of_right ?_ (congrArg Hom.hom (hh.unique (h₂.comp h₄))) h₃.pb
  rw [h₁.eq, h₄.eq]
  exact h₂.pb.paste_horiz (isPullback_hom h)


theorem isPullback_baseChange (h : IsPullback fst₀ snd₀ f g) (u : T ⟶ S) :
    IsPullback (fst₀.baseChange u) (snd₀.baseChange u) (f.baseChange u) (g.baseChange u) :=
  Cart.isPullback h (comm_baseChange _ _) (comm_baseChange _ _)
    (comm_baseChange _ _) (comm_baseChange _ _)

instance (u : T ⟶ S) : PreservesFiniteLimits (baseChangeFunctor u) := by
  have : PreservesLimit (Functor.empty.{0} (SFT S)) (baseChangeFunctor u) :=
    preservesLimit_of_preserves_limit_cone (isTerminal S)
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        ((isTerminal T).ofIso (baseChangeBaseIso u).symm))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (baseChangeFunctor u)
  have : PreservesLimitsOfShape WalkingCospan (baseChangeFunctor u) :=
    preservesLimitsOfShape_walkingCospan_of_forall_isPullback fun _ _ _ f g _ =>
      have h := IsPullback.of_hasPullback f g
      ⟨_, _, _, h, isPullback_baseChange h u⟩
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

instance (u : S ⟶ T) [IsSFT u] : PreservesLimitsOfShape WalkingCospan (postFunctor u) :=
  have : PreservesLimitsOfShape WalkingCospan (postFunctor u ⋙ forget T) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (forget S))
  preservesLimitsOfShape_of_reflects_of_preserves _ (forget T)


/-! ## Finite coproducts -/

theorem isSFT_of_finite (u : S ⟶ T) [IsFinite u] : IsSFT u where

instance : IsSFT (initial.to S) := isSFT_of_finite _

instance {X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) [hf : IsSFT f] [hg : IsSFT g] :
    IsSFT (coprod.desc f g) := by
  rw [show coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 S) (𝟙 S) by
    apply coprod.hom_ext <;> simp]
  have : IsSFT (coprod.map f g) := IsZariskiLocalAtTarget.coprodMap _ _ hf hg
  have : IsSFT (coprod.desc (𝟙 S) (𝟙 S)) := isSFT_of_finite _
  infer_instance

private def nil (S : Scheme.{u}) : SFT S := ⟨_, initial.to S⟩

private def nilIsInitial (S : Scheme.{u}) : IsInitial (nil S) :=
  .ofUniqueHom (fun _ => ⟨initial.to _, initial.hom_ext _ _⟩)
    (fun _ _ => Hom.ext (initial.hom_ext _ _))


instance : ReflectsColimitsOfSize.{v} (forget S) := by
  refine ⟨fun {J _} => ⟨fun {F} => ⟨?_⟩⟩⟩
  intro c h
  let f (d : Cocone F) : c.pt.X ⟶ d.pt.X := h.desc ((forget S).mapCocone d)
  have hf (d : Cocone F) (j) : (c.ι.app j).hom ≫ f d = (d.ι.app j).hom := h.fac _ _
  refine ⟨{ desc := fun d => ⟨f d, ?_⟩
            fac := fun d j => Hom.ext (hf d j)
            uniq := ?_ }⟩
  · apply h.hom_ext
    intro j
    change (c.ι.app j).hom ≫ _ = (c.ι.app j).hom ≫ _
    erw [← Category.assoc, hf, Hom.over, Hom.over]
  · intro d m hm
    apply Hom.ext
    exact h.uniq ((forget S).mapCocone d) m.hom fun j => congrArg Hom.hom (hm j)

private def twoCofan (A B : SFT S) : BinaryCofan A B :=
  BinaryCofan.mk (P := ⟨_, coprod.desc A.π B.π⟩)
    ⟨coprod.inl, coprod.inl_desc ..⟩ ⟨coprod.inr, coprod.inr_desc ..⟩

private def twoOK (A B : SFT S) :
    IsColimit ((forget S).mapCocone (twoCofan A B)) :=
  (isColimitMapCoconeBinaryCofanEquiv _ _ _).symm (coprodIsCoprod A.X B.X)

instance : HasFiniteCoproducts (SFT S) :=
  have := (nilIsInitial S).hasInitial
  have : ∀ {A B : SFT S}, HasColimit (Limits.pair A B) := fun {A B} =>
    HasColimit.mk ⟨_, isColimitOfReflects _ (twoOK A B)⟩
  have := hasBinaryCoproducts_of_hasColimit_pair (SFT S)
  hasFiniteCoproducts_of_has_binary_and_initial

private theorem forget_two :
    PreservesColimitsOfShape (Discrete WalkingPair) (forget S) := by
  have : ∀ A B : SFT S, PreservesColimit (Limits.pair A B) (forget S) := fun A B =>
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfReflects _ (twoOK A B)) (twoOK A B)
  exact ⟨fun {F} => preservesColimit_of_iso_diagram _ (diagramIsoPair F).symm⟩

instance (ι : Type*) [Finite ι] :
    PreservesColimitsOfShape (Discrete ι) (forget S) :=
  have : PreservesColimit (Functor.empty.{0} (SFT S)) (forget S) :=
    preservesColimit_of_preserves_colimit_cocone (nilIsInitial S)
      ((isColimitMapCoconeEmptyCoconeEquiv _ _).symm initialIsInitial)
  have := preservesColimitsOfShape_pempty_of_preservesInitial (forget S)
  have := forget_two (S := S)
  PreservesFiniteCoproducts.of_preserves_binary_and_initial _ ι

instance : FinitaryExtensive (SFT S) :=
  finitaryExtensive_of_preserves_and_reflects (forget S)

instance (u : S ⟶ T) [IsSFT u] (ι : Type*) [Finite ι] :
    PreservesColimitsOfShape (Discrete ι) (postFunctor u) :=
  have : PreservesColimitsOfShape (Discrete ι) (postFunctor u ⋙ forget T) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete ι) (forget S))
  preservesColimitsOfShape_of_reflects_of_preserves _ (forget T)

instance (u : T ⟶ S) (ι : Type*) [Finite ι] :
    PreservesColimitsOfShape (Discrete ι) (baseChangeFunctor u) := by
  refine ⟨fun {F} => ⟨?_⟩⟩
  intro c hc
  let d := (baseChangeFunctor u).mapCocone c
  let α : (F ⋙ baseChangeFunctor u) ⋙ forget T ⟶ F ⋙ forget S := {
    app := fun i => ((F.obj i).cart u).hom
    naturality := fun _ _ f => baseChange_cart _ _ }
  have he := FinitaryPreExtensive.isUniversal_finiteCoproducts
    (isColimitOfPreserves (forget S) hc)
  refine Nonempty.map (fun h => isColimitOfReflects (forget T) h) ?_
  refine he ((forget T).mapCocone d) α (c.pt.cart u).hom ?_ ?_ ?_
  · exact NatTrans.ext (funext fun _ => (baseChange_cart _ _).symm)
  · exact fun _ _ f => (comm_baseChange (F.map f) u).pb.flip
  · exact fun i => (comm_baseChange (c.ι.app i) u).pb.flip

end AlgebraicGeometry.SFT
