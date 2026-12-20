module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport.Independence
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Open
public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# Local calculation by a tubular neighborhood

Suppose `f` is a system of equations, smooth coordinates near a
point `x` on their zero locus. We give the supported cohomology
stalk calculation (before passage to stalks):

* A scalar times the symbol is zero only if the scalar is zero.
* Étale locally around `x`, every class becomes a scalar times
  the symbol (in other degrees, zero).

For this we get a map from an étale neighborhood to affine space
over some base, inducing an isomorphism on cohomology with support.
Then apply the model calculation.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {n d : ℕ} {X Y B : Scheme.{0}}

namespace Tube

open AlgebraicGeometry.AffineSpace

abbrev A (d : ℕ) (B : Scheme.{0}) := 𝔸(Fin d; B)

section Zero

variable (d) (B)

def zeroSection : B ⟶ A d B := homOfVector (𝟙 B) 0

lemma section_over : zeroSection d B ≫ A d B ↘ B = 𝟙 B :=
  homOfVector_over ..

instance : IsClosedImmersion (zeroSection d B) := by
  have : IsClosedImmersion (zeroSection d B ≫ A d B ↘ B) := by
    rw [section_over]; infer_instance
  exact .of_comp _ (A d B ↘ B)

lemma cuts : Cuts (coord B) (zeroSection d B).ker := by
  rw [ker_origin _ (section_over _ _), cuts_iff]
  · intro x
    simp only [stalk_originIdeal, raw_apply]
  · intro i
    rw [zeroSection, rawMap_homOfVector, Pi.zero_apply, rawOf_eq, map_zero]

lemma locus_zeroSection :
    locus (coord B) = Set.range (zeroSection d B) := by
  rw [(cuts d B).locus_eq, Scheme.Hom.support_ker,
    (zeroSection d B).isClosedEmbedding.isClosed_range.closure_eq]

lemma section_map (p : X ⟶ B) :
    zeroSection d X ≫ map (Fin d) p = p ≫ zeroSection d B := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, (isPullback_map p).w, ← Category.assoc, section_over,
      Category.id_comp, Category.assoc, section_over, Category.comp_id]
  · intro i
    rw [Scheme.Hom.comp_appTop_apply, Scheme.Hom.comp_appTop_apply]
    simp [zeroSection]
end Zero

lemma lift_unique {W : Scheme.{0}} {f : Y ⟶ X} {i : W ⟶ X} [IsClosedImmersion i]
    {j : W ⟶ Y} (sq : IsPullback j (𝟙 W) f i)
    (p : X.GeomPt) (hp : p.center ∈ Set.range i) :
    Subsingleton (p.Lift f) := by
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced p.hom i (by
    rintro _ ⟨s,rfl⟩
    rw [Subsingleton.elim s default]; exact hp)
  have h (u : p.Lift f) : u.hom = g ≫ j := by
    have e := sq.lift_snd _ _ (u.fac.trans hg.symm)
    rw [Category.comp_id] at e
    exact (sq.lift_fst _ _ (u.fac.trans hg.symm)).symm.trans (by rw [e])
  exact ⟨fun u v => OverPoint.Lift.ext ((h u).trans (h v).symm)⟩

/-- Tube from any étale map to the affine model. -/
lemma of_etale (g : X ⟶ A d B) [Etale g] (x : X)
    (hx : g x ∈ locus (coord B)) :
    let E := pullback g (zeroSection d B)
    ∃ (T : Scheme.{0}) (j : T ⟶ X) (a : T ⟶ A d E) (t : E ⟶ T),
      Etale j ∧ x ∈ Set.range j ∧ Etale a ∧
      j ≫ g = a ≫ map (Fin d) (pullback.snd _ _) ∧
      IsPullback t (𝟙 E) a (zeroSection d E) := by
  intro E
  let i := pullback.fst g (zeroSection d B)
  let p := pullback.snd g (zeroSection d B)
  let m := map (Fin d) p
  have : Etale m := MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_map p).flip inferInstance
  have w : i ≫ g = zeroSection d E ≫ m :=
    pullback.condition.trans (section_map ..).symm
  let s := pullback.lift _ _ w
  have h : s ≫ pullback.fst g m = i := pullback.lift_fst ..
  have : Mono s := mono_of_mono_fac h
  obtain ⟨V,t,ht,sq⟩ := NisTube.shrink (zeroSection d E) (𝟙 _) (pullback.snd g m) s
    ((pullback.lift_snd ..).trans (Category.id_comp _).symm)
  refine ⟨V, V.ι ≫ pullback.fst g m, V.ι ≫ pullback.snd g m, t, inferInstance, ?_,
    inferInstance, by rw [Category.assoc, Category.assoc, pullback.condition], sq⟩
  have : x ∈ Set.range i := by
    rw [Scheme.Pullback.range_fst, ← locus_zeroSection]
    exact hx
  obtain ⟨y,hy⟩ := this
  exact ⟨t y, show (t ≫ V.ι ≫ pullback.fst g m) y = x by rw [← Category.assoc, ht, h, hy]⟩

variable {k : Type} [Field k]
variable (π : X ⟶ Sp k) (x : X) (f : Fin d → Γ(X, ⊤))
variable (hc : π.Coord x (fun i => X.germOs ⊤ x trivial (f i)))

include hc in
lemma chart :
    ∃ (Y B : Scheme.{0}) (v : Y ⟶ X) (q : B ⟶ Sp k) (g : Y ⟶ A d B),
      IsAffine Y ∧ Etale v ∧ x ∈ Set.range v ∧ LocallyOfFiniteType q ∧ Etale g ∧
      g ≫ map (Fin d) q = v ≫ homOfVector π f := by
  let S := A d (Sp k)
  let l := ULift.{0} (Fin ((homOfVector π f).rdim x))
  let B := 𝔸(l; Sp k)
  let e : 𝔸(l; S) ≅ A d B := IsPullback.isoIsPullback S B
    (isPullback_map (S ↘ Sp k)).flip (isPullback_map (B ↘ Sp k))
  have he : e.hom ≫ map (Fin d) (B ↘ Sp k) = (𝔸(l; S) ↘ S) :=
    IsPullback.isoIsPullback_hom_fst ..
  obtain ⟨U,hx,a,ha,w⟩ := ((coord_iff_homOfVector ..).mp hc).exists_affineSpace
  obtain ⟨V,hV,hxV,_⟩ := exists_isAffineOpen_mem_and_subset
    (show (⟨x,hx⟩ : U.toScheme) ∈ (⊤ : U.toScheme.Opens) from trivial)
  refine ⟨V, B, V.ι ≫ U.ι, B ↘ Sp k, V.ι ≫ a ≫ e.hom, hV, inferInstance, ⟨⟨_,hxV⟩,rfl⟩,
    inferInstanceAs (LocallyOfFiniteType (B ↘ Sp k)), inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, he, w, Category.assoc]

include hc in
lemma neighborhood (hx : x ∈ locus f) :
    ∃ (T E : Scheme.{0}) (j : T ⟶ X) (p : E ⟶ Sp k)
      (a : T ⟶ A d E) (t : E ⟶ T),
      Etale j ∧ x ∈ Set.range j ∧ IsSFT p ∧ Etale a ∧
      j ≫ π = a ≫ A d E ↘ E ≫ p ∧
      (∀ i, a.appTop (coord E i) = j.appTop (f i)) ∧
      IsPullback t (𝟙 E) a (zeroSection d E) := by
  obtain ⟨Y,B,v,q,g,_,_,⟨y,rfl⟩,_,_,w⟩ := chart π x f hc
  have wg (i) : g.appTop (coord B i) = v.appTop (f i) := by
    rw [← map_appTop_coord q, ← Scheme.Hom.comp_appTop_apply, w,
      Scheme.Hom.comp_appTop_apply, homOfVector_appTop_coord]
  have hy : g y ∈ locus (coord B) := by
    change y ∈ g ⁻¹' locus (coord B)
    rw [← locus_map, funext wg, locus_map]
    exact hx
  let E := pullback g (zeroSection d B)
  let p := pullback.snd g (zeroSection d B)
  obtain ⟨T,j,a,t,_,⟨z,hz⟩,_,wa,sq⟩ := of_etale g y hy
  have : IsAffine E := isAffine_of_isAffineHom (pullback.fst g (zeroSection d B))
  refine ⟨T, E, j ≫ v, p ≫ q, a, t, inferInstance, ⟨z, congrArg v hz⟩, ⟨⟩, inferInstance,
    ?_, ?_, sq⟩
  · rw [← homOfVector_over π f, ← Category.assoc, Category.assoc j,
      ← w, ← Category.assoc j, wa]
    simp only [Category.assoc, (isPullback_map q).w]
    rw [← Category.assoc _ _ q, (isPullback_map p).w, Category.assoc]
  · intro i
    rw [← map_appTop_coord p, ← Scheme.Hom.comp_appTop_apply, ← wa,
      Scheme.Hom.comp_appTop_apply, wg, Scheme.Hom.comp_appTop_apply]

end Tube

/-! ### Ordinary local calculation -/

namespace Tube

section

private lemma global_eq {S : Site} (A : CxSh S) (p : S.pt) (i) (x y : A.globalCx.H i)
    (h : (A.globalEval p).H i x = (A.globalEval p).H i y) :
    ∃ U, Nonempty (S.ptOver U p) ∧
      (A.globalRes (S.yon U)).H i x = (A.globalRes (S.yon U)).H i y := by
  obtain ⟨U,⟨u⟩⟩ := S.inhabited p
  change ((A.chartEval u).comp (A.globalRes _)).H i x =
    ((A.chartEval u).comp (A.globalRes _)).H i y at h
  rw [Cx.Hom.comp_H] at h
  obtain ⟨V,v,j,_,e⟩ := (A.chartEval_H_eq u i _ _).mp h
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H] at e
  exact ⟨V,⟨v⟩,e⟩

variable {R : Type} [CommRing R] {i : ℤ}

lemma aug_eval_bijective (p : X.GeomPt) :
    Function.Bijective (fun c => ((ambient R).globalEval p).H i
      ((Et.augMap X R).H i c)) := by
  simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  exact (Et.coeff R X).augment_qiso ⟨_, Et.coeff_isGE _ _⟩ p i

lemma const_injective (x : X) : Function.Injective (Et.constClass (A := R) X) :=
  ((aug_eval_bijective (R := R) (i := 0) (OverPoint.ofPoint x)).1.of_comp).comp
    (Cx.single.HEquiv 0 R).symm.injective

lemma locally_aug (x : X) (c : Et.cohom R X i) :
    ∃ (Y : Scheme.{0}) (j : Y ⟶ X) (_ : Etale j) (_ : x ∈ Set.range j)
      (b : (Cx.single 0 R).H i),
      Et.pullH R j i c = (Et.augMap Y R).H i b := by
  let p := OverPoint.ofPoint x
  obtain ⟨b,hb⟩ := (aug_eval_bijective p).2 (((ambient R).globalEval p).H i c)
  obtain ⟨U,hu,h⟩ := global_eq (ambient R) p i c _ hb.symm
  change X.EtChart at U
  refine ⟨_, U.hom, inferInstance, ?_, b, ?_⟩
  · simpa [p] using (p.nonempty_lift_iff U.hom).mp hu
  · have he := congrArg ((baseRead R U.hom).H i) h
    simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H] at he
    rw [← Et.pull_augMap U.hom]
    exact he
end

/-! ### Consequences with supports -/

variable {k : Type} [Field k] [IsAlgClosed k] (z : KummerRoot n k)
variable (π : X ⟶ Sp k) (x : X) (f : Fin d → Γ(X, ⊤))
variable (hc : π.Coord x (fun i => X.germOs ⊤ x trivial (f i)))
variable {S : Set X} (hs : locus f = S) (hx : x ∈ S)
variable [CycleClass.EtaleBundleFormula] [EtHomotopy]
include hc hx

open AlgebraicGeometry.AffineSpace

lemma send_neighborhood {u v : ℤ} (e : 2*d+v = u) :
    ∃ (T E : Scheme.{0}) (j : T ⟶ X) (p : T ⟶ E),
      Etale j ∧ x ∈ Set.range j ∧
      Function.Bijective (send ((z.sp.pull π).pull j) p (fun i => j.appTop (f i))
        ((locus_map f j).le.trans (Set.preimage_mono hs.le)) e) := by
  obtain ⟨T,E,j,q,a,t,_,hxj,_,_,w,ef,sq⟩ := neighborhood π x f hc (hs.ge hx)
  let p := a ≫ A d E ↘ E
  have hT : a ⁻¹' locus (coord E) = j ⁻¹' S := by
    rw [← locus_map, funext ef, locus_map, hs]
  have hr : locus (coord E) ⊆ Set.range a := by
    rw [locus_zeroSection d E]
    rintro _ ⟨x,rfl⟩
    exact ⟨t x, show (t ≫ a) x = _ by rw [sq.w, Category.id_comp]⟩
  have b := excise (ZMod n) _ a (locus_closed _) (fun _ hp =>
    lift_unique sq _ ((locus_zeroSection d E).le hp)) hr hT u
  refine ⟨T, E, j, p, inferInstance, hxj, ?_⟩
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    (b.comp (model z q d e))
  dsimp only [Function.comp_def]
  rw [pull_send _ _ _ _ _ _ p a (𝟙 E) (Category.comp_id _ |>.symm),
    Et.pullH_id, LinearMap.id_apply, ← KummerRoot.pull_comp, ← w, KummerRoot.pull_comp]
  simp only [funext ef]

lemma symbol_injective :
    Function.Injective (fun r : ZMod n => r • symbol (z.sp.pull π) f hs.le) := by
  obtain ⟨T,E,j,p,_,⟨y,_⟩,b⟩ := send_neighborhood z π x f hc hs hx (add_zero _)
  intro r s h
  dsimp only at h
  have g := congrArg (pull j (.refl (j ⁻¹' S))) h
  rw [map_smul, map_smul, pull_symbol] at g
  exact const_injective (p y) (b.1 (by rw [send_const, send_const]; exact g))

lemma locally_send {u v : ℤ} (e : 2*d+v = u) (y : H (ZMod n) S u) :
    ∃ (T E : Scheme.{0}) (j : T ⟶ X) (p : T ⟶ E)
      (_ : Etale j) (_ : x ∈ Set.range j) (b : (Cx.single 0 (ZMod n)).H v),
      pull j (.refl (j ⁻¹' S)) y =
        send ((z.sp.pull π).pull j) p (fun i => j.appTop (f i))
          ((locus_map f j).le.trans (Set.preimage_mono hs.le)) e ((Et.augMap E _).H v b) := by
  obtain ⟨T,E,j,p,_,⟨t,ht⟩,g⟩ := send_neighborhood z π x f hc hs hx e
  obtain ⟨c,hc⟩ := g.2 (pull j (.refl (j ⁻¹' S)) y)
  obtain ⟨E',i,_,ht',b,hb⟩ := locally_aug (p t) c
  let a := pullback.fst p i
  refine ⟨_, E', a ≫ j, pullback.snd p i, inferInstance, ?_, b, ?_⟩
  · obtain ⟨t',h⟩ := (Scheme.Pullback.range_fst p i).ge (show t ∈ p ⁻¹' Set.range i from ht')
    exact ⟨t',(congrArg j h).trans ht⟩
  · rw [← pull_pull a j (.refl ((a ≫ j) ⁻¹' S)) (.refl (j ⁻¹' S)), ← hc]
    erw [pull_send _ p _ _ _ _ (pullback.snd p i) a i pullback.condition]
    rw [hb, KummerRoot.pull_comp]
    simp only [Scheme.Hom.comp_appTop_apply]

lemma locally_symbol (y : H (ZMod n) S (2*d)) :
    ∃ (T : Scheme.{0}) (j : T ⟶ X) (_ : Etale j) (_ : x ∈ Set.range j) (r : ZMod n),
      pull j (.refl (j ⁻¹' S)) y =
      pull j (.refl (j ⁻¹' S)) (r • symbol (z.sp.pull π) f hs.le) := by
  obtain ⟨T,E,j,p,_,hxj,b,hb⟩ := locally_send z π x f hc hs hx (add_zero _) y
  obtain ⟨r,rfl⟩ := (Cx.single.HEquiv 0 (ZMod n)).symm.surjective b
  refine ⟨T,j,inferInstance,hxj,r,?_⟩
  rw [hb, ← Et.constClass_def, send_const, map_smul, pull_symbol]

include z hs in
lemma locally_zero {i} (hi : i ≠ 2*(d : ℤ)) (y : H (ZMod n) S i) :
    ∃ (T : Scheme.{0}) (j : T ⟶ X) (_ : Etale j) (_ : x ∈ Set.range j),
      pull j (.refl (j ⁻¹' S)) y = 0 := by
  obtain ⟨T,E,j,p,_,hxj,b,hb⟩ := locally_send z π x f hc hs hx
    (show 2*d+(i-2*d) = i by omega) y
  refine ⟨T,j,inferInstance,hxj,?_⟩
  have _ := Cx.single.subsingleton (A := ZMod n) (show i-2*d ≠ 0 by omega)
  obtain ⟨b, _, rfl⟩ := Cx.cl_surj b
  rw [hb, Subsingleton.elim b 0, Cx.cl_zero, map_zero, map_zero]

end Tube

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
