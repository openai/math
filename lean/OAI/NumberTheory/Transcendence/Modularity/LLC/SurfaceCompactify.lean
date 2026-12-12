module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceCoproduct
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize

/-! # Compactification by normalization -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

variable {S U : Scheme.{0}}

/-- Two integral factorizations through LLP are isomorphic. -/
private lemma unique (f : X ⟶ S) [IsIntegralHom f] (g : Y ⟶ S) [IsIntegralHom g]
    (p : U ⟶ X) (hp : IntegralLLP p) (q : U ⟶ Y) (hq : IntegralLLP q)
    (e : p ≫ f = q ≫ g) : ∃ a : X ≅ Y, a.hom ≫ g = f := by
  obtain ⟨a, ha, ha'⟩ := hp.lift e.symm
  have : IsIntegralHom a := (IsIntegralHom.comp_iff (g := g)).mp (by rw [ha']; infer_instance)
  obtain ⟨b, hb, hb'⟩ := hq.lift (ha.trans (Category.comp_id q).symm)
  have : IsIntegralHom b := (IsIntegralHom.comp_iff (g := a)).mp (by rw [hb']; infer_instance)
  obtain ⟨c, -, hc⟩ := hp.lift (hb.trans (Category.comp_id p).symm)
  have : a = c := by rw [← Category.id_comp a, ← hc, Category.assoc, hb', Category.comp_id]
  exact ⟨⟨a,b,this.symm ▸ hc,hb'⟩,ha'⟩

private lemma recover (i : U ⟶ S) [IsOpenImmersion i]
    (j : Y ⟶ U) [IsIntegralHom j] (f : X ⟶ S) [IsIntegralHom f]
    {P : Scheme.{0}} (p : P ⟶ Y) (hp : IntegralLLP p)
    (q : P ⟶ X) (hq : IntegralLLP q) [QuasiCompact q] [QuasiSeparated q]
    (e : q ≫ f = p ≫ j ≫ i) : ∃ a, IsPullback a j f i := by
  let r := pullback.lift q (p ≫ j) (by rwa [Category.assoc])
  have rr : r ≫ pullback.fst f i = q := pullback.lift_fst ..
  have sq : IsPullback (𝟙 _) r q (pullback.fst f i) := by
    refine .mk' (by rw [rr, Category.id_comp]) (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
    exact fun _ a _ h => ⟨a, Category.comp_id _, (cancel_mono (pullback.fst f i)).mp
      (by rw [Category.assoc, rr, h])⟩
  obtain ⟨a, h⟩ := unique j (pullback.snd f i) p hp r (hq.base_change sq) (pullback.lift_snd ..).symm
  exact ⟨a.hom ≫ pullback.fst f i, (IsPullback.of_hasPullback _ _).of_iso'
    a (.refl _) (.refl _) (.refl _) (by simp) (by simp [h]) (by simp) (by simp)⟩

private lemma integral_one : AlgebraicGeometry.IsIntegral POne := normal_line.integral

attribute [local instance] integral_one

private lemma finite_generic (g : Y ⟶ POne) [LocallyQuasiFinite g] (η : Y)
    (h : g η = genericPoint POne) :
    ((g.pt (Y.ptRes η)).evalOs' (genericPoint POne) (by simpa)).Finite := by
  rw [Scheme.pt.evalOs'_pt g _ _ _ (Scheme.pt.support_ptRes _) h]
  simp only [Scheme.pt.evalOs'_ptRes]
  refine (RingHom.Finite.of_surjective _ (Y.res_surjective η)).comp ?_
  have qf (z : POne) (e : g η = z) : (g.mapOs' η z e).QuasiFinite := by
    subst z; exact g.quasiFiniteAt η
  let r : POne.functionField →+* Y.Os η := g.mapOs' η _ h
  let := r.toAlgebra
  have : Algebra.QuasiFinite POne.functionField (Y.Os η) := qf _ h
  change Module.Finite POne.functionField (Y.Os η)
  exact .of_quasiFinite

private lemma noetherian_one : AlgebraicGeometry.IsNoetherian POne where
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (ProjectiveLine.π _)
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (ProjectiveLine.π _)

attribute [local instance] noetherian_one

private lemma single (i : U ⟶ POne) [IsOpenImmersion i]
    (j : Y ⟶ U) [IsFinite j] [AlgebraicGeometry.IsIntegral Y]
    (n : IsNormal Y) (hj : ∀ y, IsMax y → IsMax (j y)) :
    ∃ (X : Scheme.{0}) (a : Y ⟶ X) (g : X ⟶ POne),
      IsNormal X ∧ IsFinite g ∧ Flat g ∧ IsPullback a j g i := by
  let p := Y.ptRes (genericPoint Y)
  let y := (j ≫ i).pt p
  have e : (j ≫ i) (genericPoint Y) = genericPoint POne :=
    max_generic (max_of_flat i (hj _ generic_max))
  have hy : y.support = genericPoint POne := by simpa only [y, p, Scheme.pt.support_pt,
    Scheme.pt.support_ptRes] using e
  have := POne.charZero_of_generic y hy
  let g := y.hom.fromNormalization
  have ng : IsNormal y.hom.normalization := y.hom.normal_normalization
  have : IsFinite g := finite_normalization normal_line y hy (finite_generic _ _ e)
  have fg : Flat g := by
    refine flat g ng ?_
    intro x hx
    rw [max_generic hx, generic_normalization, hy]
    exact generic_max
  have pp : IntegralLLP p.hom := generic_llp n p (by simp [p]) (by
    unfold p
    rw [Scheme.pt.evalOs'_ptRes]; exact Y.res_surjective _)
  obtain ⟨a, sq⟩ := recover i j g p.hom pp y.hom.toNormalization
    (IntegralLLP.toNormalization y.hom) y.hom.toNormalization_fromNormalization
  exact ⟨_, a, g, ng, inferInstance, fg, sq⟩

/-- Compactify finite covers over an open of the integral projective line. -/
lemma compactify (i : U ⟶ POne) [IsOpenImmersion i]
    (j : Y ⟶ U) [IsFinite j]
    (n : IsNormal Y) (hj : ∀ y, IsMax y → IsMax (j y)) :
    ∃ (X : Scheme.{0}) (a : Y ⟶ X) (g : X ⟶ POne),
      IsNormal X ∧ IsFinite g ∧ Flat g ∧ IsPullback a j g i := by
  have : CompactSpace U := by
    exact i.isOpenEmbedding.isEmbedding.toHomeomorph.symm.compactSpace
  have : AlgebraicGeometry.IsNoetherian Y :=
    { toCompactSpace := QuasiCompact.compactSpace_of_compactSpace j
      toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (j ≫ i) }
  have := finite_max (X := Y)
  obtain ⟨V, _, _, _, -⟩ := exists_components n
  choose X a g nX finite flat sq using fun x =>
    single i ((V x).ι ≫ j) (n.restrict (V x).ι) (fun y hy => hj _ (max_of_flat (V x).ι hy))
  obtain ⟨b,h⟩ := glue_square i j _ _ _ sq
  have : IsZariskiLocalAtSource @Flat.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine ⟨_, b, Sigma.desc g, normal_sigma nX, finite_sigma _ (fun x => ?_),
    IsZariskiLocalAtSource.sigmaDesc (P := @Flat) flat, h⟩
  rw [Sigma.ι_comp_desc]
  exact finite x

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
