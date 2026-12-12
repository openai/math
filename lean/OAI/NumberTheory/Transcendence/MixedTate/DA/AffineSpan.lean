module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.AffineTests
import OAI.NumberTheory.Transcendence.MixedTate.DA.Admissible
import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Affine generation

Modulo excision, cells on affines generate. And the A¹-relations
on affines imply those for general smooth schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DA

open Cell MixedTate.BG

variable {k : Type} [Field k]

/-- Zariski dévissage. -/
lemma cover_induction (Z : SmFT k → Prop)
    (iso : ∀ {X Y}, (X ≅ Y) → Z X → Z Y)
    (aff : ∀ A : Aff k, Z A.sp)
    (cov : ∀ {X Y U V : SmFT k} (a : V ⟶ U) (b : V ⟶ Y) (i : U ⟶ X) (p : Y ⟶ X),
      IsOpenExcision i.base.hom p.base.hom →
      IsPullback a.base.hom b.base.hom i.base.hom p.base.hom →
      Z V → Z Y → Z U → Z X)
    (X : SmFT k) : Z X := by
  let P (U) := Z (X.openSub U)
  have union (U V) : P (U ⊓ V) → P V → P U → P (U ⊔ V) :=
    cov (X.openIncl inf_le_left) (X.openIncl inf_le_right)
      (X.openIncl le_sup_left) (X.openIncl le_sup_right)
      (.union U V) (isPullback_opens_inf_le le_sup_left le_sup_right)
  have base (U) (h : IsAffineOpen U) : P U := by
    have : IsAffine (X.openSub U).X := h
    obtain ⟨A,⟨e⟩⟩ := Aff.of_affine (X.openSub U)
    exact iso e (aff A)
  suffices s : P ⊤ ∧ ∀ U, IsAffineOpen U → P (⊤ ⊓ U) from iso (asIso (X.openImm ⊤)) s.1
  refine compact_open_induction_on (P := fun V => P V ∧ ∀ U, IsAffineOpen U → P (V ⊓ U))
    ⊤ isCompact_univ ⟨base _ (isAffineOpen_bot _),?_⟩ ?_
  · intro U _
    rw [bot_inf_eq]
    exact base _ (isAffineOpen_bot _)
  · rintro V _ ⟨U,hU⟩ ⟨ih,hi⟩
    change IsAffineOpen U at hU
    refine ⟨union V U (hi U hU) (base U hU) ih, fun W hW => ?_⟩
    change P ((V ⊔ U) ⊓ W)
    have : IsSeparated (Limits.terminal.from X.X) := by
      rw [← Limits.terminal.comp_from X.π]
      infer_instance
    have r := hU.inf hW
    rw [inf_sup_right]
    refine union _ _ ?_ (base _ r) (hi W hW)
    rw [inf_assoc, inf_left_comm W, inf_idem]
    exact hi _ r

abbrev etProbes (A : Cell (SmFT k)) : Prop := AffProbe A ∨ EtRel A

lemma thick_etProbes (A : Cell (SmFT k)) : Thick etProbes A := by
  refine thick_of_single ?_ A
  refine cover_induction _ (fun e => Thick.of_iso (singleIso e.symm))
    (fun A => .of (.inl (.sp A))) ?_
  intro X Y U V a b i p e w v y u
  exact (Thick.cone_iff_of_source (singleMap i) u).mp
    ((Thick.cone_iff_of_source (pairMap b i a p (SmFT.pb_comm w)) (.cone _ v y)).mp
      (.of (.inr (.nis e.isNisExcision w))))

open MonoidalCategory

private lemma tensor_et (B : Cell (SmFT k)) {A : Cell (SmFT k)} (a : EtRel A) :
    Thick EtRel (A ⊗ B) := by
  refine .of_iso (β_ A B)
    ((tensorRightDG (MonoidalCategory.tensor (SmFT k)) A).thick_all ?_ B)
  intro X
  refine .of_iso (tensorSingleLeft _ X A) ?_
  have g := SmFT.geometric_tensorLeft X
  change Thick EtRel (A.map (tensorLeft X))
  cases a with
  | rat _ _ n => exact .of_iso (mapConeNsmulIso ..) (.of (.rat _ _ n))
  | empty _ e => exact .of_iso (mapSingleIso ..) (.of (.empty _ (g.empty e)))
  | nis e w => exact .of_iso (mapSquareIso ..) (.of (.nis (g.nis e) (g.pullback w)))
  | gal h => exact .of_iso (mapGalIso ..) (.of (.gal (g.gal h)))

lemma test_span {A : Cell (SmFT k)} (a : DAgm.Test A) :
    Thick (fun B => AffTest B ∨ EtRel B) A := by
  obtain h|⟨X,rfl⟩ := test_cases a
  · exact .of (.inr h)
  let T := pair (SmFT.toBase (SmFT.line k))
  let e (Y : SmFT k) : single Y ⊗ T ≅ pair (SmFT.fst Y (SmFT.line k)) :=
    tensorSingleLeft _ Y T ≪≫ mapPairIso (tensorLeft Y) _ ≪≫ pairIso _ _ (Iso.refl _) (ρ_ Y)
      (by
        change 𝟙 _ ≫ _ = SmFT.prodMap (𝟙 Y) _ ≫ SmFT.fst _ _
        simp)
  refine .of_iso (e X).symm
    ((tensorRightDG (MonoidalCategory.tensor (SmFT k)) T).thick ?_ (thick_etProbes (single X)))
  rintro B (h|h)
  · obtain ⟨Y⟩ := h
    exact .of_iso (e _) (.of (.inl (.line Y)))
  · exact (tensor_et T h).closure_le (fun _ y => .of (.inr y))

end OAI.NumberTheory.Transcendence.DA
