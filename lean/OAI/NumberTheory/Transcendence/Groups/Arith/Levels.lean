module

public import OAI.NumberTheory.Transcendence.Groups.Arith.Adelic
public import OAI.NumberTheory.Transcendence.Groups.Arith.VLe
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
import OAI.NumberTheory.Transcendence.MumfordTate.J.Common
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Integral points as intersection with standard adelic level

`DefinedOver.IsLevel.arithmetic`: levels define arithmetic subgroups.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Modularity Topology

section Compact

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] {K L : Subgroup X}

lemma VLe.of_compact_open (hk : IsCompact (K : Set X)) (hl : IsOpen (L : Set X)) : VLe K L := by
  have := isCompact_iff_compactSpace.mp hk
  exact iff_finite.mpr
    (Subgroup.quotient_finite_of_isOpen _ (hl.preimage continuous_subtype_val))

end Compact

variable {n : Type} [Fintype n] [DecidableEq n]

lemma glEntries_map_range {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (x : GL n S) :
    x ∈ (GeneralLinearGroup.map f).range ↔ ∀ i, ∃ a, f a = glEntries x i := by
  refine ⟨?_, exists_GL_map f hf x⟩
  rintro ⟨x,rfl⟩ i
  rw [glEntries_map]
  exact ⟨_,rfl⟩

lemma mem_subpoints_int {G : Subgroup (GL n ℂ)} {x : G} :
    x ∈ subpoints G ℤ ↔ ∀ i, ∃ a : ℤ, a = glEntries x.val i :=
  glEntries_map_range _ (FaithfulSMul.algebraMap_injective ℤ ℂ) _

lemma subpoints_int_le (G : Subgroup (GL n ℂ)) :
    subpoints G ℤ ≤ subpoints G ℚ := by
  rintro x hx
  obtain ⟨y,hy⟩ := hx
  refine ⟨GeneralLinearGroup.map (algebraMap ℤ ℚ) y, ?_⟩
  rw [← hy, ← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    ← IsScalarTower.algebraMap_eq]

lemma arithmetic_int (G : Subgroup (GL n ℂ)) : Arithmetic (subpoints G ℤ) :=
  ⟨subpoints_int_le _, .refl _⟩

/-- The standard compact-open subgroup. -/
def glLevel (n : Type) [Fintype n] [DecidableEq n] : Subgroup (GL n Af) :=
  (GeneralLinearGroup.map Af.O.subtype).range

lemma mem_glLevel {x : GL n Af} : x ∈ glLevel n ↔ ∀ i, glEntries x i ∈ Af.O := by
  rw [glLevel, glEntries_map_range _ Subtype.val_injective]
  simp

lemma glLevel_isCO : (glLevel n).IsCO where
  isCompact := by
    have := isCompact_iff_compactSpace.mp Af.isCompact_O
    have : CompactSpace (Matrix n n Af.O) := matrix_compactSpace
    exact isCompact_range (MumfordTate.J.continuous_GLmap _ continuous_subtype_val)
  isOpen := by
    have e : (glLevel n : Set (GL n Af)) = {x | ∀ i, glEntries x i ∈ Af.O} :=
      Set.ext fun _ => mem_glLevel
    rw [e, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      Af.isOpen_O.preimage ((continuous_apply i).comp MumfordTate.J.continuous_glEntries)

/-- Model points form a closed subset. -/
lemma isClosed_modelPoints (R : Type) [CommRing R] [Algebra R ℂ] (s : Set (GL n ℂ))
    (A : Type) [CommRing A] [Algebra R A] [TopologicalSpace A]
    [IsTopologicalRing A] [T2Space A] :
    IsClosed (modelPoints R s A) := by
  -- As for Model.isClosed_pts in MumfordTate.J.Common.
  simp only [modelPoints, Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact ((MvPolynomial.map (algebraMap R A) p).continuous_eval.comp
    MumfordTate.J.continuous_glEntries).congr (fun x => by
      rw [Function.comp_apply, MvPolynomial.eval_map, MvPolynomial.aeval_def])

namespace DefinedOver

variable {G : Subgroup (GL n ℂ)} (h : DefinedOver ℚ (G : Set (GL n ℂ)))

lemma isClosed_afGroup : IsClosed (h.afGroup : Set (GL n Af)) := isClosed_modelPoints ..

def standardLevel : Subgroup h.afGroup := (glLevel n).subgroupOf h.afGroup

lemma isLevel_standard : IsLevel h.standardLevel :=
  let hc := glLevel_isCO.subgroupOf h.isClosed_afGroup
  ⟨hc.isCompact, hc.isOpen⟩

lemma diagonal_mem_standardLevel (x) :
    h.diagonal x ∈ h.standardLevel ↔ x.val ∈ subpoints G ℤ := by
  change GeneralLinearGroup.map Af.rat (coordsLift _ _ x) ∈ glLevel n ↔ _
  rw [mem_glLevel, mem_subpoints_int, ← map_coordsLift x,
    glEntries_map, glEntries_map]
  simp only [Function.comp_apply, Af.rat_mem_O]
  exact forall_congr' fun i => exists_congr fun z => by
    rw [← (algebraMap ℚ ℂ).injective.eq_iff, map_intCast]

lemma standardLevel_comap_map :
    (h.standardLevel.comap h.diagonal).map (subpoints G ℚ).subtype = subpoints G ℤ := by
  ext x
  refine ⟨?_, fun hx => ⟨⟨x, subpoints_int_le G hx⟩,
    (h.diagonal_mem_standardLevel _).mpr hx, rfl⟩⟩
  rintro ⟨x,hx,rfl⟩
  exact (h.diagonal_mem_standardLevel x).mp hx

variable {h} {K L : Subgroup h.afGroup}

lemma IsLevel.comm (hk : IsLevel K) (hl : IsLevel L) : K.Commensurable L :=
  (VLe.of_compact_open hk.1 hl.2).commensurable (VLe.of_compact_open hl.1 hk.2)

lemma IsLevel.conj (hk : IsLevel K) (a : h.afGroup) :
    IsLevel (K.comap (MulAut.conj a).toMonoidHom) := by
  let e : h.afGroup ≃ₜ h.afGroup :=
    (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  exact ⟨e.isClosedEmbedding.isCompact_preimage hk.1, hk.2.preimage e.continuous⟩

theorem IsLevel.arithmetic (hk : IsLevel K) (a : h.afGroup) : Arithmetic (levelAt K a) where
  rational := by rintro x ⟨x,-,rfl⟩; exact x.prop
  commensurable := by
    rw [← h.standardLevel_comap_map]
    exact VLe.comm_map (VLe.comm_comap ((hk.conj a⁻¹).comm h.isLevel_standard) _) _

end DefinedOver

end OAI.NumberTheory.Transcendence.Groups
