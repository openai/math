module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Primitive
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Embeddings
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Dense wires via generic points

For normal affines, field changes generate densely all wires between generic points.
In our applications any complex point can walk to a generic point.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Site EtSite TopologicalSpace

section

variable {K : Type} [Field K] [Countable K]
variable {S : Scheme.{0}} (f : S ⟶ Sp K) [Smooth f] [IsSeparated f]
variable [IrreducibleSpace S]

/-- A complex point can walk to a generic point (in the fixed analytic fiber). -/
lemma joinedGeneric {s : (Sp K).pt ℂ} (x : f.An s) :
    ∃ y : f.An s, Joined x y ∧ y.val.support = genericPoint S := by
  have := f.firstCountableTopology
  have := Analytic.HasBump.locallyCompactSpace (f.An s)
  have := Analytic.CManifold.lpc (f.An s)
  have d : Dense {y : f.An s | y.val.support = genericPoint S} := by
    refine (Analytic.generic_support_large ?_ ?_ ?_).1.dense
    · intro
      exact Analytic.regAt_id.subtype_val
    · exact fun _ => Scheme.le_iff_specializes.mpr (genericPoint_specializes _)
    · exact fun U hu h => f.dense_anSupport_open s hu (by
        exact fun z => closure_mono (Set.singleton_subset_iff.mpr h)
          (specializes_iff_mem_closure.mp (genericPoint_specializes _)))
  obtain ⟨y, hy, ey⟩ := d.inter_open_nonempty (pathComponent x)
    (IsOpen.pathComponent x) ⟨x, Joined.refl x⟩
  exact ⟨y, hy, ey⟩

end

open Groups Function
variable {A : Type} [CommRing A] [IsDomain A]

/-- At a generic point, conjugation loops are dense in the étale fundamental
group. Adapted from FiniteMeasurement/Spectrum for a field, using normality in addition. -/
private lemma dense_loop [IsIntegrallyClosed A] (x : Pt A)
    (hx : Injective x.toRingHom) :
    Dense {p : Wire x x | ∃ (σ : GalC) (h : Changes σ x x), h.wire = p} := by
  let K := FractionRing A
  let := x.toRingHom.toAlgebra
  let := (IsFractionRing.lift (K := K) hx).toAlgebra
  have : IsScalarTower A K ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => (IsFractionRing.lift_algebraMap hx _).symm)
  have : CharZero K := (algebraMap K ℂ).charZero
  have changes (σ : Gal(ℂ/K)) : Changes σ.toRingEquiv x x :=
    DFunLike.ext _ _ fun _ => (σ.restrictScalars A).commutes _
  let loops : Gal(ℂ/K) →* Wire x x :=
    ⟨⟨fun σ => (changes σ).wire, EtEmbedding.id_path⟩,
      fun σ τ => EtEmbedding.comp_path (changes τ).emb (changes σ).emb⟩
  refine Dense.mono ?_ (EtSite.dense loops.range ?_)
  · rintro _ ⟨σ,rfl⟩
    exact ⟨_, changes σ, rfl⟩
  · intro B _ _ _ _ s hs
    let s' : B →ₐ[A] ℂ := Sol.equivAlgHom s
    let f := Algebra.ofId A ℂ
    have mem (b : B) : s' b ∈ f.range := by
      have : s' b ∈ (⊥ : IntermediateField K ℂ) :=
        (Fields.fixed_iff K _).mp fun σ =>
          ((changes σ).emb.path_trSol s b).symm.trans
            (DFunLike.congr_fun (hs _ ⟨σ, rfl⟩) b)
      obtain ⟨k, hk : algebraMap K ℂ _ = s' b⟩ := this
      have int : _root_.IsIntegral A k := by
        rw [← isIntegral_algebraMap_iff (B := ℂ), hk]
        exact (Algebra.IsIntegral.isIntegral (R := A) b).map _
      obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
      exact ⟨a, (IsScalarTower.algebraMap_apply A K ℂ a).trans hk⟩
    let e := AlgEquiv.ofInjective f hx
    refine ⟨e.symm.toAlgHom.comp (s'.codRestrict _ mem), Sol.ext fun b => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨s' b, mem b⟩)

lemma dense_changes [Countable A] [IsIntegrallyClosed A] (x y : Pt A)
    (hx : Injective x.toRingHom) (hy : Injective y.toRingHom) :
    Dense {p : Wire x y | ∃ (σ : GalC) (h : Changes σ x y), h.wire = p} := by
  have : Countable (FractionRing A) := by
    refine Function.Surjective.countable (f := fun ab : A × A =>
      algebraMap A (FractionRing A) ab.1 / algebraMap A _ ab.2) ?_
    intro x
    obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (A := A) x
    exact ⟨⟨a,b⟩, h⟩
  obtain ⟨σ, hσ⟩ := Detector.conjugate (IsFractionRing.lift (K := FractionRing A) hx)
    (IsFractionRing.lift hy)
  have h : Changes σ x y := DFunLike.ext _ _ fun a => by
    simpa using hσ ((algebraMap A _) a)
  refine Dense.mono ?_
    ((h.wire.trans_right_bijective (r := Arch.toGeomPt x)).surjective.denseRange.dense_image
      (FPath.continuous_trans.comp (continuous_id.prodMk continuous_const)) (dense_loop x hx))
  rintro _ ⟨_, ⟨τ, g, rfl⟩, rfl⟩
  have i : Changes (τ.trans σ) x y :=
    (congrArg σ.toRingHom.comp g).trans h
  exact ⟨_, i, g.emb.comp_path h.emb⟩

variable (K : Type) [Field K] [Countable K] [Algebra K A] [Algebra.Smooth K A]

include K
lemma walksGeneric (x : Pt A) : ∃ y : Pt A, Joined x y ∧ Injective y.toRingHom := by
  let f := Sp.map (algebraMap K A)
  have : Smooth f := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  obtain ⟨y, h, e⟩ := joinedGeneric f (s := f.pt x) ⟨x, rfl⟩
  refine ⟨y.val, h.map continuous_subtype_val, ?_⟩
  rw [RingHom.injective_iff_ker_eq_bot, ← Sp.support_asIdeal_field]
  exact congrArg PrimeSpectrum.asIdeal (e.trans (genericPoint_eq_bot_of_affine _))

/-- A closed, composable predicate on wires can be tested on walks and
generic field changes. -/
lemma wire_induction [EtaleAnFacts]
    (P : ∀ x y : Pt A, Wire x y → Prop)
    (closed : ∀ x y, IsClosed {w | P x y w})
    (trans : ∀ x y z p q, P x y p → P y z q → P x z (p.trans q))
    (walk : ∀ x y p, P x y (walkWire p))
    (chg : ∀ x y : Pt A, Injective x.toRingHom → Injective y.toRingHom →
      ∀ (σ : GalC) (c : Changes σ x y), P x y c.wire)
    (x y : Pt A) (w : Wire x y) : P x y w := by
  have : Smooth (Sp.map (algebraMap K A)) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)
  have := Sp.countable_ring (Sp.map (algebraMap K A))
  have := Shared.isIntegrallyClosed_of_smooth K A
  obtain ⟨x', ⟨p⟩, hx⟩ := walksGeneric K x
  obtain ⟨y', ⟨q⟩, hy⟩ := walksGeneric K y
  obtain ⟨w, rfl⟩ := (walkWire (.mk p)).trans_left_bijective.surjective w
  obtain ⟨w, rfl⟩ := (walkWire (.mk q.symm)).trans_right_bijective.surjective w
  refine trans _ _ _ _ _ (walk ..) (trans _ _ _ _ _ ?_ (walk ..))
  exact closure_minimal (by rintro _ ⟨σ,c,rfl⟩; exact chg _ _ hx hy σ c)
    (closed _ _) (dense_changes x' y' hx hy w)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
