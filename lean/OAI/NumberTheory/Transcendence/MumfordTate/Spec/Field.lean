module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Compare
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Along
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Galois
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Exact
public import OAI.NumberTheory.Transcendence.Groups.RSys.Weaken
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.Group.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Post
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# Change of field for comparisons
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix Cell AlgebraicGeometry CategoryTheory

/-- Basic lens inputs. -/
class Basics : Prop extends ArchTheory, ArtinKit, Frames.Existence,
    EtCellContinuous.{0} where
  etFinite : EtFinite

theorem Basics.assemblyStep [ArchTheory] [ArtinKit] [Frames.Existence]
    [EtCellContinuous.{0}] [EtFinite] : Basics := { etFinite := inferInstance }

variable {K : Type} [Field K] {s : K →+* ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Lens s n}


variable [Basics]

theorem generatedMhs (h : Generated s X) : X.IsMHS LI.hod := by
  refine RSys.Pred.generate_le ?_ (RSys.tensorClosed_isMHS ⊤ LI.hod) _ _ _ _ h
  rintro _ _ _ _ ⟨_, -, -, _, a, rfl⟩
  exact ⟨_, lens_hasMHS a⟩

theorem generatedReadable (h : Generated s X) : Readable X := by
  refine RSys.Pred.generate_le ?_ readable_closed _ _ _ _ h
  rintro _ _ _ _ ⟨_, -, -, _, a, rfl⟩
  have := Basics.etFinite
  exact readable a

variable {L : Type} [Field L] [Algebra K L] {t : L →+* ℂ} (ht : t.comp (algebraMap K L) = s)
variable [FiniteDimensional K L]

theorem mono₀_changeField (h : Generated s X) (p) :
    zIdentityComponent (Mono (changeField X (galAt_le ht)) p) =
      zIdentityComponent (Mono X p) := by
  let ρ := (generatedReadable h).rep p
  let i := Subgroup.inclusion (galAt_le ht)
  refine zIdentityComponent_zSubgroupClosure_eq
    (G := (ρ.comp i).range) (H := ρ.range) ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact ⟨_, rfl⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_map ρ, Subgroup.relIndex_map_map, top_sup_eq,
    Subgroup.relIndex_top_right]
  exact ne_zero_of_dvd_ne_zero (finiteIndex_galAt ht).index_ne_zero
    (Subgroup.index_dvd_of_le le_sup_left)

theorem Compared.change (h : Generated s X) (hc : Compared X) :
    Compared (changeField X (galAt_le ht)) := by
  intro p
  rw [mono₀_changeField ht h]
  exact hc p

theorem Bounds.change {a : Prop} (h : Generated s X) (hb : Bounds X a) :
    Bounds (changeField X (galAt_le ht)) a where
  compared ha := (hb.compared ha).change ht h
  contained p := by rw [mono₀_changeField ht h]; exact hb.contained p
  red p := by rw [mono₀_changeField ht h]; exact hb.red p

omit [Basics] in
private lemma discrete :
    DiscreteTopology ((Sp.map (algebraMap K L)).fiberPt (Sp.pt s)) := by
  let := s.toAlgebra
  let F (x : (Sp.map (algebraMap K L)).fiberPt (Sp.pt s)) : L →ₐ[K] ℂ :=
    { Sp.ptEquiv x.val with
      commutes' := by
        have h := x.property
        rw [Sp.map_pt] at h
        exact RingHom.congr_fun (Sp.ptEquiv.symm.injective h) }
  have := Finite.of_injective F (by
    intro x y e
    exact Subtype.ext (Sp.ptEquiv.injective (congrArg AlgHom.toRingHom e)))
  infer_instance

variable [CharZero K]

theorem finite_field :
    Generated t ≤ (Generated s).Weaken ⊤ (forget (galAt_le ht)) := by
  apply RSys.Pred.generate_le _ ((Primitive s).tensorClosed_generate.weaken ..)
  let u := Sp.map (algebraMap K L)
  have : IsFinite u := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have := Algebra.FormallyEtale.of_isSeparable K L
  have : Algebra.FinitePresentation K L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale K L := {}
  have : Etale u := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

  have : IsProjective u := .of_finite _
  have : IsSFT u := ⟨⟩
  have : DiscreteTopology (u.fiberPt (Sp.pt s)) := discrete
  rintro _ _ _ _ ⟨Y, hsmooth, hprojective, i, a, rfl⟩
  obtain ⟨m, ⟨b⟩⟩ := Frames.Existence.fin (single (Y.post u)) s i
  let e : (single Y).post u ≅ single (Y.post u) := mapSingleIso (SFT.postFunctor u) Y
  refine ⟨FI.of (Fin m), b.lens, .of ⟨_, inferInstanceAs (Smooth (Y.π ≫ u)),
    inferInstanceAs (IsProjective (Y.π ≫ u)), i, b, rfl⟩,
    lens_sq_along _ _ _ (((single Y).toPost u).rcomp e.hom) ht ?_⟩
  intro x
  obtain ⟨z, rfl⟩ := (single Y).surjective_pullB_toPost u _ _ (Geo.hol_pt_comp ht) x
  refine ⟨pullB _ _ _ e.inv z, ?_⟩
  rw [Along.pullB_rcomp]
  apply congrArg
  rw [← LinearMap.comp_apply, ← pullS_comp]
  simp

omit [Basics] [CharZero K] in
/-- All generated lenses satisfy the comparison. -/
def AllCompared (s : K →+* ℂ) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Lens s n), Generated s X → Compared X

omit [Basics] [CharZero K] in
def AllBounds (s : K →+* ℂ) (a : Prop) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Lens s n), Generated s X → Bounds X a

include ht

theorem AllCompared.finite (h : AllCompared s) : AllCompared t := by
  intro _ _ _ X hx
  obtain ⟨_, Y, hy, hxy⟩ := finite_field ht _ _ _ _ hx
  exact ((h Y hy).change ht hy).of_gen hxy.generatedBy

theorem AllBounds.finite {a : Prop} (h : AllBounds s a) : AllBounds t a := by
  intro _ _ _ X hx
  obtain ⟨_, Y, hy, hxy⟩ := finite_field ht _ _ _ _ hx
  exact ((h Y hy).change ht hy).of_gen hxy.generatedBy

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
