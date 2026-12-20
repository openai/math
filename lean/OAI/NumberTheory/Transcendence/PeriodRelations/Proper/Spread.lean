module
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import OAI.NumberTheory.Transcendence.Deep.PBC.Chow
import OAI.NumberTheory.Transcendence.Geo.Limit.Local
import OAI.NumberTheory.Transcendence.Geo.Proj.Equations
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-!
## Proper spread

The witness we spread for universal closedness is that a point lies
in the image of some finitely presented projective. `BoxProjective.lift_point`
starts us off (after target localization). It may only give finite type,
so we approximate the closed subscheme of projective space by bounding
its equations. The witness condition is patch-open, so compactness of
the patch topology lets us spread at one point at a time.

Final instance assumes BasicFacts from the seed assembly.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme IdealSheafData Filter
open OAI.NumberTheory.Transcendence.Spread

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Proper

variable {X Y P S : Scheme.{0}}

/-- Extend morphisms off an intersection of closed subschemes. -/
lemma thicken {I : Type} [Preorder I] [OrderTop I] [Stages I]
    [CompactSpace P] [QuasiSeparatedSpace P]
    {Z : I → Scheme.{0}} (e : ∀ i, Z i ⟶ P) [∀ i, IsClosedImmersion (e i)]
    (mono : Monotone (fun i => (e i).ker))
    (limit : ∀ (W : Scheme.{0}) (g : W ⟶ P),
      (∀ i, i ≠ ⊤ → (e i).ker ≤ g.ker) → (e ⊤).ker ≤ g.ker)
    (p : P ⟶ S) (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (a : Z ⊤ ⟶ X) (ha : a ≫ f = e ⊤ ≫ p) :
    ∃ i ≠ ⊤, ∃ (u : Z ⊤ ⟶ Z i) (b : Z i ⟶ X),
      u ≫ b = a ∧ b ≫ f = e i ≫ p := by
  let T : Tower I := {
    obj := Z
    map h := IsClosedImmersion.lift _ _ (mono h)
    map_refl i := by rw [← cancel_mono (e i), IsClosedImmersion.lift_fac, Category.id_comp]
    map_comp {i _ _} _ _ := by
      rw [← cancel_mono (e i), Category.assoc]
      simp only [IsClosedImmersion.lift_fac] }
  have w {i j} (h : i ≤ j) : T.map h ≫ e i = e j := IsClosedImmersion.lift_fac ..
  have cl {i j} (h : i ≤ j) : IsClosedImmersion (T.map h) := by
    have : IsClosedImmersion (T.map h ≫ e i) := by rw [w]; infer_instance
    exact .of_comp _ (e i)
  let k : Stage I := Classical.ofNonempty
  have lim : T.Limiting := by
    apply Tower.Limiting.mk
    · intro W b h
      let g := b k ≫ e k
      have aux (i : Stage I) : b i ≫ e i = g := by
        obtain ⟨j, hij, hkj⟩ := exists_ge_ge i k
        dsimp only [g]
        rw [← h i j hij, ← h k j hkj, Category.assoc, w, Category.assoc, w]
      have le : (e ⊤).ker ≤ g.ker := limit W g fun i hi => by
        rw [← aux ⟨i,hi⟩]
        exact Hom.le_ker_comp _ _
      refine ⟨IsClosedImmersion.lift _ _ le, fun i => ?_⟩
      rw [← cancel_mono (e i), Category.assoc, w, IsClosedImmersion.lift_fac, aux]
    · intro _ _ _ h
      exact (cancel_mono _).mp (h k)
  have : T.Good :=
    ⟨fun i => (quasiCompact_iff_compactSpace (e i)).mp inferInstance,
      fun i => quasiSeparatedSpace_of_quasiSeparated (e i),
      fun _ => inferInstance, lim⟩
  obtain ⟨i,hi,h,b,hb,hb'⟩ :=
    (T.descends_map k.property f (e k ≫ p) a (by rw [ha, ← Category.assoc, w])).exists_stage
  rw [← Category.assoc, w] at hb'
  exact ⟨i,hi,_,b,hb,hb'⟩

section
variable {ι R : Type} [Finite ι] [CommRing R]
local notation "B" => Sp R ⨯ PSpace ι

omit [Finite ι] in
lemma thickening_control [CompactSpace Y] [QuasiSeparatedSpace Y] (y : Y ⟶ B)
    (g : X ⟶ B) (h : ∀ I : (B).IdealSheafData, I.FG → I ≤ y.ker → I ≤ g.ker) :
    y.ker ≤ g.ker := by
  refine PSpace.ker_le_of_polys y g ?_
  rintro q ⟨⟨d,hd⟩, hq⟩
  have r := PSpace.reg_poly hd
  obtain ⟨I,hI⟩ := exists_ideal_line r
  have aux {W : Scheme.{0}} (a : W ⟶ B) :
      I ≤ a.ker ↔ a.rawMap (PSpace.poly q) = 0 := by
    rw [a.le_ker_iff_stalk, funext_iff]
    exact forall_congr' fun _ => by
      rw [hI, Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker
  exact (aux _).mp (h I (fg_line r hI) ((aux _).mpr hq))

lemma thicken_pSpace (y : Y ⟶ B) [IsClosedImmersion y] (p : B ⟶ S)
    (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (a : Y ⟶ X) (ha : a ≫ f = y ≫ p) :
    ∃ (Y' : Scheme.{0}) (j : Y' ⟶ B), IsClosedImmersion j ∧
      LocallyOfFinitePresentation j ∧
      ∃ (u : Y ⟶ Y') (b : Y' ⟶ X), u ≫ b = a ∧ b ≫ f = j ≫ p := by
  have := (quasiCompact_iff_compactSpace (y ≫ prod.fst)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (y ≫ prod.fst)
  let D := {I : (B).IdealSheafData // I.FG ∧ I ≤ y.ker}
  have : Nonempty D := ⟨⟨_,fg_bot,bot_le⟩⟩
  have : IsDirectedOrder D := ⟨fun i j => ⟨⟨_, i.2.1.sup j.2.1, sup_le i.2.2 j.2.2⟩,
    Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩⟩
  let Z : WithTop D → Scheme.{0} := WithTop.recTopCoe Y fun i => i.val.subscheme
  let e : ∀ i, Z i ⟶ B := WithTop.recTopCoe y fun i => i.val.subschemeι
  have hk (i : D) : (e i).ker = i.val := ker_subschemeι i.val
  have := (quasiCompact_iff_compactSpace (prod.fst : B ⟶ _)).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated (prod.fst : B ⟶ _)
  have (i : WithTop D) : IsClosedImmersion (e i) :=
    WithTop.recTopCoe (inferInstanceAs (IsClosedImmersion y))
      (fun i => inferInstanceAs (IsClosedImmersion i.val.subschemeι)) i
  suffices ∃ i ≠ ⊤, ∃ (u : Z ⊤ ⟶ Z i) (b : Z i ⟶ X),
      u ≫ b = a ∧ b ≫ f = e i ≫ p by
    obtain ⟨i,hi,h⟩ := this
    obtain ⟨i,rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact ⟨_,e i,inferInstance, (fg_iff_fp i.val).mp i.2.1,h⟩
  refine thicken e ?_ ?_ p f _ ha
  · intro i j le
    dsimp only
    induction i using WithTop.recTopCoe
    · rw [top_unique le]
    case coe i =>
      rw [hk]
      induction j using WithTop.recTopCoe
      · exact i.2.2
      case coe j =>
        rw [hk]
        exact (WithTop.coe_le_coe.mp le : i ≤ j)
  · intro W g hg
    refine thickening_control y g fun I hI h => ?_
    exact (hk ⟨I,hI,h⟩).ge.trans (hg _ WithTop.coe_ne_top)
end

/-- Pointwise certificate. -/
def Covered (f : X ⟶ S) (x : X) : Prop :=
  ∃ (Y : Scheme.{0}) (a : Y ⟶ X), IsFP a ∧ IsProjective (a ≫ f) ∧ x ∈ Set.range a

lemma covered [IsAffine S] (f : X ⟶ S) [IsProper f] [LocallyOfFinitePresentation f] (x : X) :
    Covered f x := by
  obtain ⟨Y,a,b,h,-,hp⟩ := BoxProjective.lift_point f (X.fromSpecResidueField x)
  have := hp.isProjective
  have hc := IsProjective.of_isClosedImmersion S.isoSpec.hom
  let g := (a ≫ f) ≫ S.isoSpec.hom
  obtain ⟨ι,fin,i,hi⟩ := (inferInstance : IsProjective g).embedding
  let q : Spec Γ(S, ⊤) ⨯ PSpace ι ⟶ _ := prod.fst
  obtain ⟨Y',j,hj,hf,u,a',hu,ha'⟩ := thicken_pSpace (prod.lift g i) (q ≫ S.isoSpec.inv) f a
    (by rw [prod.lift_fst_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have : IsFP q := MorphismProperty.of_isPullback (P := @IsFP)
    (IsPullback.of_hasBinaryProduct' _ _).flip (isFP_PSpace ι)
  have : IsFP (a' ≫ f) := by rw [ha']; exact .mk
  refine ⟨Y',a',.of_comp _ f,?_,?_⟩
  · have := IsProjective.of_isClosedImmersion j
    have := IsProjective.of_isClosedImmersion S.isoSpec.inv
    rw [ha']
    infer_instance
  · refine ⟨u (b Classical.ofNonempty),?_⟩
    rw [← Hom.comp_apply, hu, ← Hom.comp_apply, h]
    exact fromSpecResidueField_apply ..

lemma Covered.bc {f : X ⟶ S} {g : Y ⟶ P} {u : Y ⟶ X} {v : P ⟶ S}
    (sq : IsPullback u g f v) {y : Y} (h : Covered f (u y)) :
    Covered g y := by
  obtain ⟨_,a,hfp,hp,h⟩ := h
  have sq' := IsPullback.of_hasPullback a u
  refine ⟨_,pullback.snd a u,inferInstance,
    MorphismProperty.of_isPullback (P := @IsProjective) (sq'.paste_vert sq) hp,?_⟩
  rw [← Set.image_univ, ← Set.preimage_univ (f := pullback.fst a u),
    image_preimage_eq_of_isPullback sq', Set.image_univ]
  exact h

open Spectral Topology

lemma patch [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ S) :
    IsPatchClosed {x : X | ¬Covered f x} := by
  rw [show {x : X | ¬Covered f x} = ⋂ Y : Scheme.{0}, ⋂ a : Y ⟶ X, ⋂ _ : IsFP a,
      ⋂ _ : IsProjective (a ≫ f), (Set.range a)ᶜ by ext; simp [Covered]]
  refine isPatchClosed_iInter fun Y => isPatchClosed_iInter fun a =>
    isPatchClosed_iInter fun _ => isPatchClosed_iInter fun _ => Tower.patchClosed ?_
  rw [isConstructible_compl, ← Set.image_univ]
  exact a.isConstructible_image .univ

lemma closed (f : X ⟶ S) [QuasiCompact f] (h : ∀ x, Covered f x) :
    UniversallyClosed f := by
  apply UniversallyClosed.of_valuativeCriterion
  apply ValuativeCriterion.Existence.of_specializingMap
  intro Y T g u v sq y t hy
  obtain ⟨_,a,_,hp,w,rfl⟩ := Covered.bc sq.flip (y := y) (h _)
  have := IsProjective.isProper (a ≫ v)
  obtain ⟨z,hz,hz'⟩ := (a ≫ v).isClosedMap.specializingMap (show (a ≫ v) w ⤳ t from hy)
  exact ⟨a z, Specializes.map hz a.continuous, hz'⟩

public instance [BasicFacts.{0}] : Spreads @IsProper.{0} := by
  apply Tower.spreads_of_target
  intro I _ _ _ _ X S _ _ f cart fp proper aff
  suffices h : ∀ᶠ i in stages I, ∀ x, Covered (f i) x by
    filter_upwards [h, cart.spread @IsSeparated (by intro; infer_instance)
      inferInstance] with i hi _
    have := closed (f i) hi
    exact .mk
  refine X.eventually_forall _ (fun _ => patch _) (fun _ _ u _ => Covered.bc (cart u)) fun x => ?_
  obtain ⟨A,a,fa,proj,y,rfl⟩ := covered (f ⊤) x
  have d : X.DescendsWith (@IsFP) a :=
    (Approximation.descends X a).mono fun _ ⟨_,_,_,fp',sq⟩ => ⟨_,_,_,fp',sq,fp'⟩
  obtain ⟨i,hi,h⟩ := d.family.exists_stage
  obtain ⟨T,u,hc,hf,-,rfl,e⟩ := h hi
  cases eq_of_heq e
  have := hc.good hf
  obtain ⟨j,hj,pj⟩ := ((hc.comp (cart.after hi)).spread @IsProjective
    (fun j => show LocallyOfFinitePresentation (u j ≫ f j.val) from inferInstance)
    proj).exists_stage
  refine ⟨j.val, Tower.After.ne hj, _,u j,hf _,pj,T.map le_top y,?_⟩
  rw [← Hom.comp_apply, hc.w]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.Proper
