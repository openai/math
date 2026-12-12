module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts.SmoothOpens
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.Geo.RET.Trace
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineJacobian
import OAI.Analysis.PolynomialPatch
import Mathlib.Analysis.Analytic.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Scheme.StalkInstances

/-!
# Monodromy under finite maps

Restriction to a finite cover preserves connected monodromy. For a finite
morphism of schemes, the corresponding assertion on point loci follows by
restriction to smooth opens where the map is étale.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts

open CategoryTheory AlgebraicGeometry Set Topology

variable {P : CF} {X Y : SchFT P}

lemma lqf_etale [AlgebraicGeometry.IsReduced X.X] [AlgebraicGeometry.IsReduced Y.X]
    (f : Y ⟶ X) [LocallyQuasiFinite f.hom] (b : Y.X) (h : IsMax (f.hom b)) :
    f.hom.EtaleAt b := by
  let R := X.X.Os (f.hom b)
  let S := Y.X.Os b
  let : Field R := (Scheme.isField_os_of_isMax h).toField
  let : Field S := (Scheme.isField_os_of_isMax
    (f.hom.strictMono_of_locallyQuasiFinite.isMax_of_apply h)).toField
  let : Algebra P R := (Sp.pre (X.X.fromSpecStalk (f.hom b) ≫ X.π)).toAlgebra
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap P R).injective
  let : Algebra R S := (f.hom.mapOs b).toAlgebra
  have : Module.Finite R S :=
    Algebra.QuasiFinite.iff_of_isArtinianRing.mp (f.hom.quasiFiniteAt b)
  exact ⟨f.hom.fpAt b, Algebra.FormallyEtale.of_isSeparable R S⟩

lemma trim [AlgebraicGeometry.IsReduced X.X] [AlgebraicGeometry.IsReduced Y.X]
    (g : Y ⟶ X) [IsFinite g.hom] {a : X.X} (h : IsMax a)
    (U : X.X.Opens) (m : a ∈ U) :
    ∃ V : X.X.Opens, a ∈ V ∧ V ≤ U ∧
      IsFinite (g.openSub _ V le_rfl).hom ∧ Etale (g.openSub _ V le_rfl).hom := by
  let S := {b | g.hom.EtaleAt b}
  have o : IsOpen S :=
    isOpen_iff_mem_nhds.mpr (fun _ hm => Scheme.Hom.EtaleAt.eventually hm)
  let V : X.X.Opens := ⟨U \ (g.hom '' Sᶜ),
    U.isOpen.sdiff (g.hom.isClosedMap _ o.isClosed_compl)⟩
  have pb := g.isPullback_openSub V
  refine ⟨V, ⟨m, ?_⟩, fun _ => And.left,
    MorphismProperty.of_isPullback (P := @IsFinite) pb.flip inferInstance,
    Scheme.Hom.etale_iff_forall_etaleAt.mpr (fun z => ?_)⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb (lqf_etale g b h)
  · apply Scheme.Hom.EtaleAt.baseChange pb.flip
    exact not_not.mp (fun h => z.property.2 ⟨_, h, rfl⟩)

variable {x : Points X} {y : Points Y}

lemma closureScheme_map (f : Y ⟶ X) [IsFinite f.hom] (e : f.an (pin P) y = x) :
    ∃ g : closureScheme y ⟶ closureScheme x, g ≫ (supportClosure x).imm = (supportClosure y).imm ≫ f ∧
      IsFinite g.hom ∧ g.hom (supp (liftedPoint y)) = supp (liftedPoint x) := by
  have r : f.hom (supp y) = supp x := congrArg supp e
  have sub : supportClosure y ≤ (supportClosure x).pull f :=
    closure_minimal (singleton_subset_iff.mpr (show supp y ∈ f.hom ⁻¹' (supportClosure x : Set X.X)
      from by rw [mem_preimage, r]; exact supp_mem_supportClosure)) (isClosed_closure.preimage f.hom.continuous)
  let g := f.restrictLocus _ _ sub
  have eq := f.restrictLocus_imm _ _ sub
  change g ≫ _ = _ at eq
  have : IsFinite (g.hom ≫ (supportClosure x).imm.hom) := by
    rw [← SFT.comp_hom, eq, SFT.comp_hom]
    infer_instance
  refine ⟨g, eq, IsFinite.of_comp _ (supportClosure x).imm.hom, ?_⟩
  apply (supportClosure x).imm.hom.isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, eq, SFT.comp_hom, Scheme.Hom.comp_apply,
    supp_liftedPoint, supp_liftedPoint]
  exact r

public lemma passage (f : Y ⟶ X) [IsFinite f.hom] (e : f.an (pin P) y = x) :
    ∃ (D : SmoothNeighborhood y) (E : SmoothNeighborhood x) (p : openSubscheme D.u ⟶ openSubscheme E.u),
      IsFinite p.hom ∧ Etale p.hom ∧ p ≫ openMap E.u = openMap D.u ≫ f := by
  obtain ⟨g, eq, _, r⟩ := closureScheme_map f e
  have hm : IsMax (supp (liftedPoint x)) :=
    fun z _ => isGenericPoint_liftedPoint.specializes (mem_univ z)
  obtain ⟨U, m, sub, fin, et⟩ :=
    trim g hm (main x) ((mem_openPoints_iff _).mp (smoothNeighborhood x).mem)
  let V : LocusOpens y := g.hom ⁻¹ᵁ U
  have smooth := isSmooth_iff.mpr sub
  have : Smooth (openSubscheme U).π := smooth
  let p : openSubscheme V ⟶ openSubscheme U := g.openSub _ U le_rfl
  have : Etale p.hom := et
  have left : Smooth (openSubscheme V).π := by rw [← p.over]; infer_instance
  have hy : g.hom (supp (liftedPoint y)) ∈ U := r.symm ▸ m
  let D : SmoothNeighborhood y := ⟨V, left, (mem_openPoints_iff _).mpr hy⟩
  let E : SmoothNeighborhood x := ⟨U, smooth, (mem_openPoints_iff _).mpr m⟩
  refine ⟨D, E, p, fin, et, ?_⟩
  have h : p ≫ (closureScheme x).openImm U = (closureScheme y).openImm V ≫ g :=
    g.openSub_imm V U le_rfl
  change p ≫ openMap U = openMap V ≫ f
  rw [openMap, openMap, ← Category.assoc, h, Category.assoc, eq, Category.assoc]

section

open FundamentalGroup

variable {A B C' : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C']
  {a : A} {b : B} {c : C'}

public lemma map_rfl (f : C(A, B)) :
    mapOfEq f (x := a) rfl = FundamentalGroup.map f a := by
  ext
  rw [mapOfEq_apply]
  simp

public lemma map_comp (f : C(A, B)) (g : C(B, C')) {h : C(A, C')} (eh : g.comp f = h)
    (ef : f a = b) (eg : g b = c) (e : h a = c) :
    (mapOfEq g eg).comp (mapOfEq f ef) = mapOfEq h e := by
  subst h b
  cases eg
  refine Eq.trans ?_ (map_rfl (g.comp f) (a := a)).symm
  rw [map_rfl, map_rfl]
  exact MonoidHom.ext fun _ => (Path.Homotopic.Quotient.map_comp).symm

end

section Matrix

open Matrix Groups FundamentalGroup

variable {n : Type} [Fintype n] [DecidableEq n]

@[expose] public def connectedClosure (H : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  zIdentityComponent (zSubgroupClosure (H : Set (GL n ℂ)))

/-- The subgroup shrinks by finite index and preserves connected monodromy. -/
@[expose] public def IsFiniteIndexRestriction (H K : Subgroup (GL n ℂ)) : Prop :=
  H ≤ K ∧ (H.subgroupOf K).FiniteIndex ∧ connectedClosure H = connectedClosure K

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem cover_index (f : C(Y, X)) (hf : IsCoveringMap f)
    (y : Y) (hy : Set.Finite (f ⁻¹' {f y})) :
    (FundamentalGroup.map f y).range.FiniteIndex := by
  have := hy.fintype
  apply Subgroup.finiteIndex_of_le (H := (hf.monodromyPerm (f y)).ker)
  intro g hg
  let e : f ⁻¹' {f y} := ⟨y, rfl⟩
  have he : hf.monodromy g e = e := by
    change hf.monodromyPerm (f y) g e = e
    rw [show hf.monodromyPerm (f y) g = 1 from hg]
    rfl
  obtain ⟨h, hh⟩ := (Curves.Covering.monodromy_eq_iff hf g e e).mp he
  refine ⟨FundamentalGroup.fromPath h, ?_⟩
  exact hh.trans (by simp)

/-- Restricting loop actions to loops from a finite cover preserves
connected monodromy. Applies to any Betti monodromy representation;
in particular to a marking action that is a homomorphism. -/
private theorem finite_monodromy (f : C(Y, X)) (hf : IsCoveringMap f)
    (y : Y) (hy : Set.Finite (f ⁻¹' {f y})) (a : FundamentalGroup X (f y) →* GL n ℂ) :
    let G := a.range
    let H := (a.comp (FundamentalGroup.map f y)).range
    H ≤ G ∧ (H.subgroupOf G).FiniteIndex ∧
      zIdentityComponent (zSubgroupClosure (H : Set (GL n ℂ))) =
        zIdentityComponent (zSubgroupClosure (G : Set (GL n ℂ))) := by
  intro G H
  have le : H ≤ G := fun _ ⟨h, e⟩ => ⟨_, e⟩
  have fi : H.relIndex G ≠ 0 := by
    unfold G
    rw [← Subgroup.index_comap, ← Subgroup.finiteIndex_iff]
    have := cover_index f hf y hy
    exact Subgroup.finiteIndex_of_le (H := (FundamentalGroup.map f y).range)
      (by rintro _ ⟨h, rfl⟩; exact ⟨h, rfl⟩)
  exact ⟨le, ⟨fi⟩, zIdentityComponent_zSubgroupClosure_eq le fi⟩

end

/-- Raw image under finite étale pullback. -/
public theorem finite_cover {S : Scheme.{0}} {s : S.pt ℂ} {A B : SFT S} (f : B ⟶ A)
    [IsFinite f.hom] [Etale f.hom] {a : A.pt s} {b : B.pt s} (h : f.an s b = a)
    (ρ : FundamentalGroup (A.pt s) a →* GL n ℂ) :
    IsFiniteIndexRestriction (ρ.comp (mapOfEq (f.an s) h)).range ρ.range := by
  subst a
  rw [map_rfl]
  have hc := f.finCovering_pt (b := s)
  exact finite_monodromy _ hc.covering _ (hc.finite_fiber _) ρ

/-- Image on the locus under finite pullback. -/
public theorem finite_locus (f : Y ⟶ X) [IsFinite f.hom] (e : f.an (pin P) y = x)
    (ρ : FundamentalGroup (Points X) x →* GL n ℂ) :
    IsFiniteIndexRestriction (monodromyImage (ρ.comp (mapOfEq (f.an (pin P)) e))) (monodromyImage ρ) := by
  obtain ⟨D, E, p, _, _, t⟩ := passage f e
  let s := pin P
  have eq : ((openMap E.u).an s).comp (p.an s) = (f.an s).comp ((openMap D.u).an s) :=
    congrArg (fun g => SFT.Hom.an g s) t
  obtain ⟨b, hb⟩ := D.lift
  have hb' : ((f.an s).comp ((openMap D.u).an s)) b = x :=
    (congrArg (f.an s) hb).trans e
  have ha : (openMap E.u).an s (p.an s b) = x :=
    (DFunLike.congr_fun eq b).trans hb'
  rw [← D.monodromyImage_openMap _ hb, ← E.monodromyImage_openMap _ ha, MonoidHom.comp_assoc,
    map_comp _ _ rfl hb e hb', ← map_comp _ _ eq rfl ha hb', ← MonoidHom.comp_assoc]
  exact finite_cover p rfl _

end Matrix

open AlgebraicLocus MvPolynomial Filter

variable {k : Type} [Field k] [Algebra k ℂ] {A B : SchFT k} [Smooth A.π]

public lemma Presentation.retracts {V : Chart A} (G : Presentation V) : OAI.Analysis.HasLocalAnalyticRetractions G.dom := by
  have : Algebra.Smooth k V.A := RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp
    (show Smooth (Sp.map (algebraMap k V.A)) by rw [← V.over]; infer_instance))
  rw [show G.dom = coordinatePoints k G.a from Set.ext fun _ =>
    G.equations.trans (mem_coordinatePoints_iff G.gen).symm]
  apply OAI.Analysis.hasLocalAnalyticRetractions_of_eventually
  intro z hz
  obtain ⟨S, p, -, b, e⟩ := exists_jacobian_patch G.gen hz
  obtain ⟨r, a, h⟩ := OAI.Analysis.exists_analytic_retraction hz S p b e
  refine ⟨r, a, h.mono fun _ h => h.1, ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with _ hr hy using hr.2 hy

lemma supp_route {U : Set A.X} (o : IsOpen U) (z : Points A) :
    OAI.Analysis.HasAnalyticAvoidanceAt (supp ⁻¹' U) z := by
  obtain ⟨V, t, rfl⟩ := eval_exists z
  obtain ⟨G⟩ := V.exists_presentation
  rw [← G.eval_span]
  refine OAI.Analysis.HasAnalyticAvoidanceAt.of_openEmbedding G.emb (G.retracts.analyticAvoidanceAt (fun w hw => ?_) _)
  obtain ⟨p, hp, s⟩ := G.refine_basic
    (V.mem_range.mp (G.range_eval.subset (mem_range_self w))) o hw
  exact ⟨fun y => aeval y p, fun _ _ =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p,
    (G.mem_basic p w).mp hp, fun u h => by_contra fun n => h (s ((G.mem_basic p u).mpr n))⟩

/-- Any path between two complex points, after taking their images,
can be homotoped into the open (indeed lifted up to endpoint homotopy).
In particular for loops. -/
public theorem move_paths (i : B ⟶ A) [IsOpenImmersion i.hom] (u v : Points B) :
    Function.Surjective (fun γ : Path.Homotopic.Quotient u v =>
      γ.map (i.an (Sp.pt (algebraMap k ℂ)))) :=
  OAI.Analysis.pathClass_map_surjective_of_analyticAvoidance _ (i.isOpenEmbedding_an _) (by
    rw [i.range_an]
    exact supp_route i.hom.isOpenEmbedding.isOpen_range) u v

end OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts
