module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAI.NumberTheory.Transcendence.MixedTate.DA.MoreSite
public import OAI.NumberTheory.Transcendence.MixedTate.DA.POne
import OAI.NumberTheory.Transcendence.Geo.Deligne.Detect

/-!
# Punctured lines

Excision proves that reduced motives of rationally punctured affine lines,
shifted by -1, are effective mixed Tate.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.MT.Pole

open DAgm

variable {k : Type} [Field k] {X Y Z : SmFT k}

abbrev Rel (f : X ⟶ Y) := (Q k).obj (Cell.pair f)

def Light (f : X ⟶ Y) : Prop := IsMT ((Rel f)⟦(-2:ℤ)⟧)

lemma pair (f : X ⟶ Y) :
    TPair ((Q k).map (Cell.singleMap f)) ((Q k).map (Cell.inCone (Cell.singleMap f))) :=
  ⟨_, triangle_distinguished _⟩

lemma rel_vert (f : X ⟶ Y) (g : Y ⟶ Z) :
    TVert (Rel f) (Rel (f ≫ g)) (Rel g) :=
  oct_cone (by rw [Cell.singleMap_comp, Functor.map_comp]) (pair f) (pair g) (pair _)

lemma Light.comp {f : X ⟶ Y} {g : Y ⟶ Z} (a : Light f) (b : Light g) : Light (f ≫ g) :=
  IsMT.ext a b ((rel_vert f g).shift _)

lemma light_iso (f : X ⟶ Y) [IsIso f] : Light f :=
  IsMT.zero ((shift_pairs _).map_isZero ((pair f).iso_f.mp
    (inferInstanceAs (IsIso (((Cell.singleFunctor _) ⋙ Q k).map f)))))

lemma Light.pull {W : SmFT k} (j : Z ⟶ W) (i : X ⟶ Y) (f : Y ⟶ W)
    [IsOpenImmersion j.base.hom] [IsOpenImmersion i.base.hom]
    (nis : IsNisExcision j.base.hom f.base.hom)
    (h : f.base.hom ⁻¹ᵁ j.base.hom.opensRange = i.base.hom.opensRange)
    (l : Light j) : Light i := by
  obtain ⟨g, pb⟩ := SmFT.exists_pb_open f i j h
  exact IsMT.iso l ((shiftFunctor _ _).mapIso (qIso (W_nis nis pb)).symm)

def Good (X : SmFT k) (U : X.X.Opens) : Prop := Light (X.openImm U)

lemma Good.transport {U : Y.X.Opens} (g : Good Y U) (f : X ⟶ Y) [IsOpenImmersion f.base.hom]
    (h : U = f.base.hom.opensRange) : Light f :=
  Light.pull (Y.openImm U) f (𝟙 Y)
    (IsOpenExcision.isNisExcision (IsOpenExcision.of_or _ _ (fun x => .inr ⟨x, rfl⟩)))
    (by change U.ι.opensRange = _; rw [U.opensRange_ι, h]) g

lemma Good.inf {U V : X.X.Opens} (a : Good X U) (b : Good X V) (h : U ⊔ V = ⊤) :
    Good X (U ⊓ V) := by
  have v : U ⊓ V ≤ V := inf_le_right
  unfold Good
  rw [← X.openIncl_imm v]
  refine Light.comp ?_ b
  refine Light.pull (X.openImm U) _ (X.openImm V) ?_ ?_ a
  · apply IsOpenExcision.isNisExcision
    apply IsOpenExcision.of_or
    intro x
    have : x ∈ U ⊔ V := by rw [h];trivial
    change x ∈ U.ι.opensRange ∨ x ∈ V.ι.opensRange
    rw [U.opensRange_ι, V.opensRange_ι]
    exact this
  · change V.ι ⁻¹ᵁ U.ι.opensRange = (X.X.homOfLE v).opensRange
    rw [U.opensRange_ι, Scheme.opensRange_homOfLE]
    ext x
    exact (and_iff_left x.property).symm

lemma good_iso (j : Z ⟶ Y) (f : X ⟶ Y) [IsOpenImmersion j.base.hom] [IsIso f.base.hom]
    (h : Light j) : Good X (f.base.hom ⁻¹ᵁ j.base.hom.opensRange) := by
  refine Light.pull j (X.openImm _) f ?_ (Scheme.Opens.opensRange_ι _).symm h
  exact (IsOpenExcision.of_or _ _ (fun x =>
    .inr (by change x ∈ f.base.hom.opensRange; rw [Scheme.Hom.opensRange_of_isIso]; trivial))).isNisExcision

lemma good_top : Good X ⊤ := by
  let f := 𝟙 X
  have i : IsIso f.base.hom := inferInstanceAs (IsIso (𝟙 X.X))
  have g := good_iso f f (light_iso (𝟙 X))
  rwa [Scheme.Hom.opensRange_of_isIso] at g

open Polynomial

abbrev D (p : k[X]) : (SmFT.line k).X.Opens := PrimeSpectrum.basicOpen p

lemma good_linear (a : k) : Good (SmFT.line k) (D (Polynomial.X - C a)) := by
  let e := Polynomial.algEquivAevalXAddC (-a)
  let f : SmFT.line k ⟶ SmFT.line k :=
    ⟨⟨Sp.map e.toAlgHom.toRingHom, by
      change _ ≫ Sp.map Polynomial.C = Sp.map Polynomial.C
      rw [← Sp.map_comp]
      exact congrArg Sp.map (RingHom.ext (fun x => e.commutes x))⟩⟩
  have : IsIso f.base.hom := by
    refine ⟨Sp.map e.symm.toAlgHom.toRingHom, ?_, ?_⟩
    · change Sp.map _ ≫ _ = _
      rw [← Sp.map_comp]
      exact (congrArg Sp.map (RingHom.ext (fun x => e.apply_symm_apply x))).trans Sp.map_id
    · change _ ≫ Sp.map _ = _
      rw [← Sp.map_comp]
      exact (congrArg Sp.map (RingHom.ext (fun x => e.symm_apply_apply x))).trans Sp.map_id
  let j := SmFT.torusToLine k
  have : IsOpenImmersion j.base.hom := inferInstanceAs (IsOpenImmersion (Gm.toA1 k).hom)
  have h : Light j := by
    let e' : Rel j ≅ (Qpos k 1)⟦(2:ℤ)⟧ :=
      (t_iso_pair_line k).some.symm ≪≫ (Q k).mapIso
        ((TpowOneIso k).symm ≪≫ TpowIso k 1)
    exact (IsMT.line 1).iso ((shiftFunctor _ (-2:ℤ)).mapIso e' ≪≫
      ((shiftFunctorAdd _ (2:ℤ) (-2)).app (Qpos k 1)).symm ≪≫
      (shiftFunctorZero _ ℤ).app _).symm
  have o : j.base.hom.opensRange = D Polynomial.X :=
    Gm.opensRange_toA1.trans (basicOpen_eq_of_affine (R := .of k[X]) Polynomial.X)
  have g := good_iso j f h
  rw [o] at g
  have eX : Polynomial.X - C a = e Polynomial.X := by simp [e, sub_eq_add_neg]
  rw [eX]
  exact g

lemma supD (p q : k[X]) (h : IsCoprime p q) : D p ⊔ D q = ⊤ := by
  apply top_unique
  intro x _
  change p ∉ x.asIdeal ∨ q ∉ x.asIdeal
  refine or_iff_not_imp_left.mpr (fun hp hq => ?_)
  obtain ⟨a, b, h⟩ := h
  exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸
    x.asIdeal.add_mem (Ideal.mul_mem_left _ a (not_not.mp hp)) (Ideal.mul_mem_left _ b hq)))

lemma good_finset (s : Finset k) :
    Good (SmFT.line k) (D (∏ a ∈ s, (Polynomial.X - C a))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, D, PrimeSpectrum.basicOpen_one] using! (good_top (X:=SmFT.line k))
  | @insert a s h ih =>
    rw [Finset.prod_insert h, D, PrimeSpectrum.basicOpen_mul]
    exact (good_linear a).inf ih (supD _ _ (IsCoprime.prod_right (fun b hb =>
      isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (ne_of_mem_of_not_mem hb h).symm).isUnit))))

lemma reduced (x : SmFT.base k ⟶ X) (i : X ⟶ SmFT.line k) (l : Light i) :
    IsMT ((Rel x)⟦(-1:ℤ)⟧) := by
  have z := (pair (x ≫ i)).iso_f.mp (isIso_base_to_line k _)
  let e := ((rel_vert x i).iso_susp z).some
  exact IsMT.iso l ((shiftFunctor _ _).mapIso e ≪≫
    ((shiftFunctorAdd _ (1:ℤ) (-2)).app (Rel x)).symm)

end OAI.NumberTheory.Transcendence.MixedTate.MT.Pole
