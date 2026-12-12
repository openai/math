module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Scheme
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Constructing morphisms from pointwise descriptions

Here is a convenient criterion to realize a family of functions
`F : X(Ω) → Y(Ω)` by a morphism from reduced X. For each geometric point
x of X, after a smooth base change find a lift realizing F over the
local ring. The lift is required to work also on generizations (all
geometric points of that local ring). There is no other compatibility
requirement — in particular the user need not prove explicit naturality
identities. The proof spreads and descends.

It is used here for constructing the elliptic curve group law.
-/

public section
noncomputable section

open CategoryTheory Limits
namespace AlgebraicGeometry

namespace Scheme

variable {X Y Z S : Scheme.{0}}

lemma exists_acpt (x : X) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (a : X.pt K), a.support = x := by
  refine ⟨AlgebraicClosure (X.residueField x), inferInstance, inferInstance,
    (X.ptRes x).map (algebraMap _ _), ?_⟩
  rw [pt.support_map]; simp


theorem Hom.ext_acpt_dom [IsReduced X] {f g : X ⟶ Y} (s : Y ⟶ S)
    [IsSeparated s] (w : f ≫ s = g ≫ s)
    (p : Z ⟶ X) [IsDominant p]
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (z : Z.pt K),
      f.pt (p.pt z) = g.pt (p.pt z)) : f = g := by
  suffices IsDominant (equalizer.ι f g) from
    ext_of_isDominant_of_isSeparated s w _ (equalizer.condition f g)
  constructor
  refine Dense.mono ?_ p.denseRange
  rintro _ ⟨x,rfl⟩
  obtain ⟨K,_,_,z,rfl⟩ := exists_acpt x
  refine ⟨equalizer.lift (p.pt z).hom (congrArg pt.hom (h z))
    (IsLocalRing.closedPoint K), ?_⟩
  erw [← comp_apply, equalizer.lift_ι]
  rfl

theorem Hom.ext_acpt [IsReduced X] {f g : X ⟶ Y} (s : Y ⟶ S)
    [IsSeparated s] (w : f ≫ s = g ≫ s)
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (x : X.pt K),
      f.pt x = g.pt x) : f = g :=
  Hom.ext_acpt_dom s w (𝟙 X) (fun _ => h _)


theorem eff_smooth_family {ι : Type*} (U : ι → Scheme.{0}) (p : ∀ i, U i ⟶ X)
    [∀ i, Smooth (p i)] (h : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    EffectiveEpiFamily U p := by
  have hc : Presieve.ofArrows U p ∈ fppfPrecoverage X := by
    rw [fppfPrecoverage, ofArrows_mem_precoverage_iff]
    exact ⟨h, fun _ => ⟨inferInstance, inferInstance⟩⟩
  rw [← Sieve.effectiveEpimorphic_family,
    Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda]
  intro Y
  exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _).isSheafFor _
    (Precoverage.generate_mem_toGrothendieck hc)


namespace StalkTest

variable (s : X ⟶ S) (t : Y ⟶ S)
  (F : ∀ {K : Type} [Field K] [IsAlgClosed K], X.pt K → Y.pt K)

structure Patch where
  U : Scheme.{0}
  p : U ⟶ X
  [smooth : Smooth p]
  g : U ⟶ Y
  over_eq : g ≫ t = p ≫ s
  V : Scheme.{0}
  q : V ⟶ U
  [dense : IsSchemeTheoreticallyDominant q]
  [qc : QuasiCompact q]
  [flat : Flat q]
  agree {K : Type} [Field K] [IsAlgClosed K] (v : V.pt K) :
    g.pt (q.pt v) = F (p.pt (q.pt v))

attribute [instance] Patch.smooth Patch.dense Patch.qc Patch.flat

variable {s t F}

/-- Two patches agree after pullback to a common smooth setting. -/
private theorem compat [IsSeparated t]
    (a b : Patch s t F) [IsReduced Z] (i : Z ⟶ a.U) (j : Z ⟶ b.U)
    [Flat i] [Flat j] (h : i ≫ a.p = j ≫ b.p) :
    i ≫ a.g = j ≫ b.g := by
  let r := pullback.fst i a.q
  let k := pullback.fst (r ≫ j) b.q
  apply Hom.ext_acpt_dom t _ (k ≫ r)

  · intro K _ _ z
    have hi : i.pt ((k ≫ r).pt z) =
        a.q.pt ((pullback.snd i a.q).pt (k.pt z)) := by
      rw [pt.pt_comp]
      exact (IsPullback.of_hasPullback _ _).pt_comm _
    have hj : j.pt ((k ≫ r).pt z) = b.q.pt ((pullback.snd (r ≫ j) b.q).pt z) := by
      rw [pt.pt_comp, ← pt.pt_comp]
      exact (IsPullback.of_hasPullback _ _).pt_comm _
    rw [pt.pt_comp (f := i), pt.pt_comp (f := j), hi,hj, a.agree, b.agree,
      ← hi, ← hj, ← pt.pt_comp i, ← pt.pt_comp j, h]
  · rw [Category.assoc, a.over_eq, ← Category.assoc, h, Category.assoc,
      ← b.over_eq, ← Category.assoc]

theorem glue [IsReduced X] [IsSeparated t]
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (x : X.pt K),
      ∃ (a : Patch s t F) (v : a.V.pt K), a.p.pt (a.q.pt v) = x) :
    ∃ f : X ⟶ Y, f ≫ t = s ∧
      ∀ {K : Type} [Field K] [IsAlgClosed K] (x : X.pt K), f.pt x = F x := by
  let U := fun a : Patch s t F => a.U
  have : EffectiveEpiFamily U Patch.p := eff_smooth_family _ _ (by
    intro x
    obtain ⟨K,_,_,x,rfl⟩ := exists_acpt x
    obtain ⟨a,v,rfl⟩ := h x
    exact ⟨a,(a.q.pt v).support,rfl⟩)
  obtain ⟨f,hf⟩ : ∃ f : X ⟶ Y, ∀ a : Patch s t F, a.p ≫ f = a.g := by
    refine ⟨_,EffectiveEpiFamily.fac U Patch.p Patch.g ?_⟩
    intro Z a b i j e
    have := Smooth.isReduced a.p
    have := Smooth.isReduced (pullback.fst a.p b.p)
    simpa only [pullback.lift_fst_assoc,pullback.lift_snd_assoc] using
      pullback.lift i j e ≫= compat a b _ _ pullback.condition
  refine ⟨f, EffectiveEpiFamily.hom_ext U Patch.p _ _ (fun a => ?_), ?_⟩
  · rw [← Category.assoc, hf,a.over_eq]
  intro K _ _ x
  obtain ⟨a,v,rfl⟩ := h x
  rw [← pt.pt_comp, hf, a.agree]


private lemma spread [IsLocallyNoetherian Z] [LocallyOfFiniteType t]
    (u : Z ⟶ S) (z : Z) (a : Y.pt (Z.Os z)) (ha : t.pt a = u.pt (Z.ptOs z)) :
    ∃ U : Z.Opens, ∃ h : z ∈ U, IsAffine U ∧
      IsSchemeTheoreticallyDominant (U.fromSpecStalkOfMem z h) ∧
      ∃ g : U.toScheme ⟶ Y, a.hom = U.fromSpecStalkOfMem z h ≫ g ∧
        g ≫ t = U.ι ≫ u := by
  obtain ⟨V,hV,g,hg,he⟩ := spread_out_of_isGermInjective' u t (x := z) a.hom
    (congrArg pt.hom ha)
  obtain ⟨U,hU,aff,le,inj⟩ := Z.exists_le_and_germ_injective z V hV
  have eq : U.fromSpecStalkOfMem z hU ≫ Z.homOfLE le = V.fromSpecStalkOfMem z hV := by
    rw [← cancel_mono V.ι]
    simp
  exact ⟨U,hU,aff,dense_stalk z aff hU inj, Z.homOfLE le ≫ g,
    by rw [← Category.assoc, eq,hg], by rw [Category.assoc,he,Z.homOfLE_ι_assoc]⟩


end StalkTest

theorem exists_hom_of_stalk_lifts [IsLocallyNoetherian X] [IsReduced X]
    (s : X ⟶ S) (t : Y ⟶ S) [IsSeparated t] [LocallyOfFiniteType t]
    (F : ∀ {K : Type} [Field K] [IsAlgClosed K], X.pt K → Y.pt K)
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (x : X.pt K),
      ∃ (Z : Scheme.{0}) (p : Z ⟶ X), Smooth p ∧ ∃ z : Z.pt K, p.pt z = x ∧
        ∃ a : Y.pt (Z.Os z.support),
          let b := p.pt (Z.ptOs z.support)
          t.pt a = s.pt b ∧
            ∀ {L : Type} [Field L] [IsAlgClosed L] (i : Z.Os z.support →+* L),
              a.map i = F (b.map i)) :
    ∃ f : X ⟶ Y, f ≫ t = s ∧
      ∀ {K : Type} [Field K] [IsAlgClosed K] (x : X.pt K), f.pt x = F x := by
  apply StalkTest.glue
  intro K _ _ x
  obtain ⟨Z,p,_,z,rfl,a,ha,hF⟩ := h x
  have := LocallyOfFiniteType.isLocallyNoetherian p
  rw [← pt.pt_comp] at ha
  obtain ⟨U,hU,_,dense,g,hg,he⟩ := StalkTest.spread (p ≫ s) z.support a ha
  let q : Sp (Z.Os z.support) ⟶ U.toScheme := U.fromSpecStalkOfMem z.support hU
  have : IsSchemeTheoreticallyDominant q := dense
  change a.hom = q ≫ g at hg
  have eq : q ≫ U.ι = (Z.ptOs z.support).hom := U.fromSpecStalkOfMem_ι ..

  have hFlat : Flat (q ≫ U.ι) := by rw [eq]; infer_instance
  have sq : IsPullback (𝟙 (Sp (Z.Os z.support))) q (q ≫ U.ι) U.ι :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  let : MorphismProperty.IsStableUnderBaseChange (@Flat.{0}) := Flat.isStableUnderBaseChange
  have : Flat q := MorphismProperty.of_isPullback (P := @Flat) sq hFlat
  have ew {L : Type} [Field L] (i : Z.Os z.support →+* L) :
      (U.ι ≫ p).pt (q.pt (Sp.pt i)) = p.pt ((Z.ptOs z.support).map i) := by
    rw [pt.pt_comp,← pt.pt_comp q,eq]
    rfl
  have ag {L : Type} [Field L] [IsAlgClosed L] (v : (Sp (Z.Os z.support)).pt L) :
      g.pt (q.pt v) = F ((U.ι ≫ p).pt (q.pt v)) := by
    obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = v := Sp.ptEquiv.symm.surjective v
    rw [ew,pt.pt_map,← hF, ← pt.pt_comp, ← hg]
    rfl
  exact ⟨{ U := U, p := U.ι ≫ p, g := g, over_eq := by rw [he,Category.assoc],
           V := Sp (Z.Os z.support), q := q, agree := ag },
    Sp.pt z.evalOs, (ew _).trans (congrArg p.pt (pt.ptOs_map_evalOs _))⟩

end Scheme


namespace SFT

variable {R : Type} [CommRing R] {X Y Z : SchFT R}

lemma exists_val_sp {A : Type} [CommRing A] (x : X.X.pt A) :
    ∃ (i : R →+* A) (a : X.pt (Sp.pt i)), a.val = x :=
  ⟨_,⟨x,(Sp.pt_toRingHom _).symm⟩,rfl⟩

lemma congr_sp {A : Type} [CommRing A] {i j : R →+* A} {T : Sort*}
    (F : ∀ i : R →+* A, X.pt (Sp.pt i) → T)
    {x : X.pt (Sp.pt i)} {y : X.pt (Sp.pt j)} (e : x.val = y.val) :
    F i x = F j y := by
  have h : Sp.pt i = Sp.pt j := by rw [← x.property,e,y.property]
  obtain rfl : i = j := Sp.ptEquiv.symm.injective h
  rw [Subtype.ext e]

lemma Hom.ext_spAC [IsReduced X.X] {f g : X ⟶ Y}
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K) (x : X.pt (Sp.pt i)),
      f.pt x = g.pt x) : f = g :=
  Hom.ext (Scheme.Hom.ext_acpt Y.π (f.over.trans g.over.symm) (by
    intro K _ _ x
    obtain ⟨i,a,rfl⟩ := exists_val_sp x
    exact congrArg Subtype.val (h i a)))


theorem exists_hom_of_sp_lifts [IsLocallyNoetherian X.X] [IsReduced X.X]
    (F : ∀ {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K),
      X.pt (Sp.pt i) → Y.pt (Sp.pt i))
    (p : Z ⟶ X) [Smooth p.hom]
    (H : ∀ {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K), Z.pt (Sp.pt i) → Prop)
    (cover : ∀ {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K) (x : X.pt (Sp.pt i)),
      ∃ z, H i z ∧ p.pt z = x)
    (lifts : ∀ {A K : Type} [CommRing A] [IsLocalRing A] [_root_.IsReduced A]
      [Field K] [IsAlgClosed K] (i : R →+* A) (z : Z.pt (Sp.pt i)) (r : A →+* K),
      [IsLocalHom r] → H _ (z.bmap r) →
      ∃ y : Y.pt (Sp.pt i), ∀ {L : Type} [Field L] [IsAlgClosed L] (j : A →+* L),
        y.bmap j = F _ ((p.pt z).bmap j)) :
    ∃ f : X ⟶ Y, ∀ {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K)
      (x : X.pt (Sp.pt i)), f.pt x = F _ x := by
  let G {K : Type} [Field K] [IsAlgClosed K] (x : X.X.pt K) : Y.X.pt K :=
    (F _ ⟨x,(Sp.pt_toRingHom _).symm⟩).val

  have e {K : Type} [Field K] [IsAlgClosed K] (i : R →+* K) (x : X.pt (Sp.pt i)) :
      G x.val = (F _ x).val :=
    congr_sp (fun _ a => (F _ a).val) rfl
  obtain ⟨f,w,hf⟩ := Scheme.exists_hom_of_stalk_lifts X.π Y.π @G (by
    intro K _ _ x
    obtain ⟨i,x,rfl⟩ := exists_val_sp x
    obtain ⟨z,hz,rfl⟩ := cover i x
    refine ⟨Z.X,p.hom,inferInstance,z.val,rfl,?_⟩
    have := Smooth.isReduced p.hom
    have : _root_.IsReduced (Z.X.Os z.val.support) := isReduced_stalk_of_isReduced ..
    obtain ⟨i',z',ez⟩ := exists_val_sp (Z.X.ptOs z.val.support)
    obtain ⟨y,hy⟩ := lifts i' z' z.val.evalOs
      ((congr_sp (@H K _ _) (show (z'.bmap z.val.evalOs).val = z.val by
        rw [pt.bmap_val,ez,Scheme.pt.ptOs_map_evalOs])).mpr hz)
    refine ⟨y.val, ?_⟩
    rw [← ez]
    exact ⟨y.property.trans (p.pt z').property.symm, fun j =>
      (congrArg Subtype.val (hy j)).trans (e _ _).symm⟩)
  exact ⟨⟨f,w⟩, fun i x => Subtype.ext ((hf x.val).trans (e i x))⟩

end SFT

end AlgebraicGeometry
