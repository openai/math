module

public import OAI.NumberTheory.Transcendence.PeriodSystems.ProbeCoordinates
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointWide
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.AlgebraicCurve.GenericFiber
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import OAI.Topology.ProductCovering
import Mathlib.RingTheory.Algebraic.Cardinality

/-!
# Finite products of marked bases

The product of the selected universal covers maps onto the product of the
geometric models by a holomorphic covering. A tuple has generic support
there exactly when every polynomial relation in any product of affine
charts holds identically on those charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open _root_.AlgebraicGeometry Analytic Set _root_.Topology CategoryTheory

variable {ι : Type}

/-- Generic over qbar on the product: in product affine charts,
no accidental polynomial relations across factors. Uses all finite
tuples of regular functions in those charts. -/
def ProductGeneric (V : ι → MarkedBase) (t : ∀ i, (V i).Cover) : Prop :=
  ∀ (P : ∀ i, AffineProbe (V i) qbar), (∀ i, (P i).IsChart) →
    ∀ (B : ι → Type) [∀ i, Fintype (B i)] (a : ∀ i, B i → (P i).A)
      (v : ∀ i, (P i).LiftedPoint), (∀ i, (P i).lift (v i) = t i) →
    ∀ (p : MvPolynomial (Σ i, B i) qbar),
      MvPolynomial.aeval (fun b => (P b.1).eval (v b.1) (a b.1 b.2)) p = 0 →
      ∀ u : ∀ i, (P i).LiftedPoint,
        MvPolynomial.aeval (fun b => (P b.1).eval (u b.1) (a b.1 b.2)) p = 0

/-! ## Marking of product -/

structure ProductModel (V : ι → MarkedBase) where
  model : SchFT qbar
  proj : ∀ i, model ⟶ (V i).baseChange (V i).field_le_qbar
  wide : MixedTate.Jets.Joint.Wide model proj

namespace ProductModel

theorem exists_productModel [Finite ι] (V : ι → MarkedBase) : Nonempty (ProductModel V) := by
  obtain ⟨X,p,h⟩ := MixedTate.Jets.Joint.Wide.exists_wide (fun i => (V i).baseChange (V i).field_le_qbar)
    (fun i => (V i).smooth_baseChange _) (fun i => (V i).quasiProjective)
  exact ⟨⟨X,p,h⟩⟩

variable {V : ι → MarkedBase} (P : ProductModel V)

def coveringPoint (t : ∀ i, (V i).Cover) : P.model.pt (complexPoint qbar) :=
  P.wide.pt.symm fun i => (V i).baseChangeCoveringPoint (V i).field_le_qbar (t i)

theorem proj_coveringPoint (t : ∀ i, (V i).Cover) (i : ι) :
    (P.proj i).pt (P.coveringPoint t) = (V i).baseChangeCoveringPoint (V i).field_le_qbar (t i) :=
  P.wide.proj_symm _ i

theorem surjective_coveringPoint : Function.Surjective P.coveringPoint := by
  intro x
  choose t ht using (fun i => (V i).surjective_baseChangeCoveringPoint (V i).field_le_qbar ((P.proj i).pt x))
  exact ⟨t, P.wide.pt.injective (funext fun i => (P.proj_coveringPoint t i).trans (ht i))⟩

variable [Finite ι]

theorem isCoveringMap_coveringPoint : IsCoveringMap P.coveringPoint := by
  let e : _ ≃ₜ _ :=
    { P.wide.pt.symm with
      continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
        (P.wide.iso_symm x).holAt.continuousAt
      continuous_invFun := continuous_pi (fun i => (P.proj i).continuous_pt _) }
  exact (OAI.Topology.isCoveringMap_pi (fun i => (V i).isCoveringMap_baseChangeCoveringPoint (V i).field_le_qbar)).homeomorph_comp e

attribute [local instance] MarkedBase.plots

theorem holIsoAt_coveringPoint (t : ∀ i, (V i).Cover) : HolIsoAt P.coveringPoint t := by
  have iso i : HolIsoAt ((V i).baseChangeCoveringPoint (V i).field_le_qbar) (t i) :=
    HolIsoAt.comp (.ofHomeomorph _
      (((V i).cart _).pb.regAt_anHomeomorph_symm _ _)
      (((V i).cart _).pb.regAt_anHomeomorph _ _)) ((V i).holIsoAt_coveringPoint _)
  exact (P.wide.iso_symm _).comp (MixedTate.Jets.Joint.iso_pi _ t iso)

include P in
theorem manifold : CManifold (∀ i, (V i).Cover) :=
  have := P.wide.smooth
  ⟨fun t => ⟨_,(P.holIsoAt_coveringPoint t).hasDim_iff.mpr (P.model.π.hasDim_an _)⟩⟩

def Generic (t : ∀ i, (V i).Cover) : Prop := IsGenericPoint (P.coveringPoint t).val.support univ

/-- Generic points are analytically large on the product cover. -/
theorem holLarge_generic : HolLarge {t | P.Generic t} := by
  have := P.manifold
  have hf t := (P.holIsoAt_coveringPoint t).holAt.subtype_val
  obtain ⟨z,hz,d⟩ := exists_generic_support hf
  have gen : IsGenericPoint z univ := by
    apply eq_univ_of_forall
    intro x
    refine closure_minimal ?_ isClosed_closure (P.model.π.denseRange_anSupport (complexPoint qbar) x)
    rintro _ ⟨y,rfl⟩
    obtain ⟨t,rfl⟩ := P.surjective_coveringPoint y
    exact specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp (hz t))
  have : Countable qbar := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ qbar).trans (by simp))
  have := P.model.π.firstCountableTopology
  unfold Generic
  simp only [show ∀ y, IsGenericPoint y univ ↔ y = z from
    fun _ => ⟨fun h => h.eq gen, by rintro rfl; exact gen⟩]
  exact (generic_support_large hf hz d).1

theorem irreducible : IrreducibleSpace P.model.X :=
  let ⟨_,h⟩ := P.holLarge_generic.dense.nonempty
  (irreducibleSpace_def _).mpr (IsGenericPoint.isIrreducible h)

end ProductModel

/-! ## Genericity in product charts -/

namespace AffineProbe.IsChart

theorem conjugacy_iff {W : MarkedBase} {Q : AffineProbe W qbar} (h : Q.IsChart)
    (v u : Q.LiftedPoint) (σ : ℂ ≃ₐ[qbar] ℂ) :
    (W.baseChangeCoveringPoint W.field_le_qbar (Q.lift v)).val.map σ.toAlgHom.toRingHom = (W.baseChangeCoveringPoint W.field_le_qbar (Q.lift u)).val ↔
    σ.toAlgHom.comp (Q.eval v) = Q.eval u := by
  have := h.immersion
  rw [Q.baseChangeCoveringPoint_lift, Q.baseChangeCoveringPoint_lift]
  change (Q.chart.pt (Q.point v).pt).map _ = Q.chart.pt (Q.point u).pt ↔ _
  rw [← Scheme.pt.pt_map, Q.chart.pt_injective.eq_iff]
  rw [← Sp.ptEquiv.injective.eq_iff]
  change Scheme.pt.toRingHom _ = Scheme.pt.toRingHom _ ↔ _
  rw [Sp.toRingHom_map, Sol.toRingHom_pt, Sol.toRingHom_pt]
  exact ⟨fun e => AlgHom.ext (RingHom.congr_fun e),
    fun e => congrArg AlgHom.toRingHom e⟩

end AffineProbe.IsChart

namespace ProductModel

open MvPolynomial

variable {V : ι → MarkedBase} (P : ProductModel V) {Q : ∀ i, AffineProbe (V i) qbar}

def liftTuple (v : ∀ i, (Q i).LiftedPoint) (i : ι) : (V i).Cover := (Q i).lift (v i)

theorem conjugacy_iff (hq : ∀ i, (Q i).IsChart)
    (v u : ∀ i, (Q i).LiftedPoint) (σ : ℂ ≃ₐ[qbar] ℂ) :
    (P.coveringPoint (liftTuple v)).val.map σ.toAlgHom.toRingHom = (P.coveringPoint (liftTuple u)).val ↔
      ∀ i, σ.toAlgHom.comp ((Q i).eval (v i)) = (Q i).eval (u i) := by
  have over : P.model.π.pt ((P.coveringPoint (liftTuple v)).val.map σ.toAlgHom.toRingHom) = complexPoint qbar := by
    rw [Scheme.pt.pt_map, (P.coveringPoint (liftTuple v)).property, complexPoint, Sp.pt_map,
      show σ.toAlgHom.toRingHom.comp (algebraMap _ _) = _ from RingHom.ext σ.commutes]
  let y : P.model.pt (complexPoint qbar) := ⟨_, over⟩
  change y.val = _ ↔ _
  rw [← Subtype.ext_iff, ← P.wide.pt.injective.eq_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [P.wide.pt_apply, P.wide.pt_apply, P.proj_coveringPoint, Subtype.ext_iff]
  change (P.proj i).hom.pt ((P.coveringPoint _).val.map _) = _ ↔ _
  rw [Scheme.pt.pt_map, ← SFT.pt_val, proj_coveringPoint]
  exact (hq i).conjugacy_iff (v i) (u i) σ

variable [Finite ι]
attribute [local instance] MarkedBase.plots

open Groups

theorem dense_chart (hq : ∀ i, (Q i).IsChart) :
    Dense {v : ∀ i, (Q i).LiftedPoint | P.Generic (liftTuple v)} :=
  P.holLarge_generic.dense.preimage
    (IsOpenEmbedding.piMap (fun i => (hq i).isOpenEmbedding_lift)).isOpenMap

section

variable {B : ι → Type} (a : ∀ i, B i → (Q i).A) [∀ i, Fintype (B i)]

def evalTuple (v : ∀ i, (Q i).LiftedPoint) (b : Σ i, B i) : ℂ :=
  (Q b.1).eval (v b.1) (a b.1 b.2)

omit [∀ i, Fintype (B i)] in
theorem evalTuple_mem_zClosureOver (hq : ∀ i, (Q i).IsChart)
    {v : ∀ i, (Q i).LiftedPoint} (hv : P.Generic (liftTuple v))
    (u : ∀ i, (Q i).LiftedPoint) :
    evalTuple a u ∈ zClosureOver qbar {evalTuple a v} := by
  refine closure_minimal ?_ (zClosed_zClosureOver.isClosed_euclidean.preimage
    (f := evalTuple a) (continuous_pi fun b => ((Q b.1).continuous_eval _).comp
      (continuous_apply _))) (P.dense_chart hq u)
  intro w hw
  obtain ⟨σ,e⟩ := PeriodRelations.IteratedIntegrals.AlgebraicCurve.conjugacy _ _ (hv.eq hw)
  have he : twist σ.toRingEquiv (evalTuple a v) = evalTuple a w :=
    funext fun b => DFunLike.congr_fun ((P.conjugacy_iff hq v w σ).mp e b.1) _
  change evalTuple a w ∈ zClosureOver qbar {evalTuple a v}
  rw [← he]
  exact twist_mem_zClosureOver (fixes_algEquiv σ) (mem_singleton _)

/-- One tuple of charts and generators suffices for genericity. -/
theorem generic_of_evalTuple_mem_zClosureOver (hq : ∀ i, (Q i).IsChart)
    (ha : ∀ i, (Q i).Generates (a i)) (v : ∀ i, (Q i).LiftedPoint)
    (hv : ∀ u, evalTuple a u ∈ zClosureOver qbar {evalTuple a v}) :
    P.Generic (liftTuple v) := by
  have : Nonempty (∀ i, (Q i).LiftedPoint) := ⟨v⟩
  obtain ⟨u,hu⟩ := (P.dense_chart hq).nonempty
  have z : zClosureOver qbar {evalTuple a v} = zClosureOver qbar {evalTuple a u} := by
    apply Subset.antisymm
    · exact zClosureOver_minimal (singleton_subset_iff.mpr (P.evalTuple_mem_zClosureOver a hq hu v))
        zClosed_zClosureOver definedOver_zClosureOver
    · exact zClosureOver_minimal (singleton_subset_iff.mpr (hv u))
        zClosed_zClosureOver definedOver_zClosureOver
  obtain ⟨σ,hσ,e⟩ := zClosureOver_singleton_eq_iff.mp z
  have m := (P.conjugacy_iff hq v u hσ.algEquiv).mpr fun i => AlgHom.ext fun b => by
    obtain ⟨p,rfl⟩ := ha i b
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply ((Q i).eval (u i)),
      comp_aeval, comp_aeval]
    exact congrArg (aeval · p) (funext fun j => congrFun e ⟨i,j⟩)
  have eq := congrArg Scheme.pt.support m
  rw [Scheme.pt.support_map] at eq
  rw [Generic, eq]
  exact hu

end

theorem generic_iff (t : ∀ i, (V i).Cover) : P.Generic t ↔ ProductGeneric V t := by
  constructor
  · intro ht Q hq B _ a v e p hp u
    exact (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mp
      (P.evalTuple_mem_zClosureOver a hq (v := v) ((show liftTuple v = t from funext e).symm ▸ ht) u) p
        (by rintro _ rfl; exact hp)
  · intro h
    choose Q hq he using fun i => (V i).exists_chart (V i).field_le_qbar le_rfl (t i)
    choose v e using he
    choose B fin a ha using fun i => (Q i).exists_generates
    rw [← show liftTuple v = t from funext e]
    exact P.generic_of_evalTuple_mem_zClosureOver a hq ha v fun u =>
      (zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mpr
        fun p hp => h Q hq B a v e p (hp _ rfl) u

end ProductModel

end OAI.NumberTheory.Transcendence.PeriodSystems
