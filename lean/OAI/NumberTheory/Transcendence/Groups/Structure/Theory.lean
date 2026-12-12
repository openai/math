module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Jordan
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs

/-!
# Structure theory interface

An assembly node collecting structure results for linear algebraic groups:
Jordan decomposition and conjugacy, reductivity, the unipotent radical, Levi subgroups.
All groups here may be disconnected.

With dependency `[StructureTheory]`, access e.g. `hG.theory.ssPart_mem`
where `hG : ZClosed (G : Set (GL n ℂ))`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Candidate for the largest normal unipotent subgroup. -/
def unipotentRadical (G : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  sSup {N | N ≤ G ∧ G ≤ Subgroup.normalizer N ∧ Unipotent N}

theorem unipotentRadical_le (G : Subgroup (GL n ℂ)) : unipotentRadical G ≤ G :=
  sSup_le fun _ h => h.1

theorem le_unipotentRadical {G N : Subgroup (GL n ℂ)}
    (h : N ≤ G) (hn : G ≤ Subgroup.normalizer N) (hu : Unipotent N) :
    N ≤ unipotentRadical G :=
  le_sSup (s := {N | N ≤ G ∧ G ≤ Subgroup.normalizer N ∧ Unipotent N}) ⟨h, hn, hu⟩

/-- A reductive complement of the unipotent radical. -/
structure IsLevi (G L : Subgroup (GL n ℂ)) : Prop where
  le : L ≤ G
  closed : ZClosed (L : Set (GL n ℂ))
  reductive : Reductive L
  disjoint : Disjoint L (unipotentRadical G)
  mul : ∀ g ∈ G, ∃ l ∈ L, ∃ u ∈ unipotentRadical G, l * u = g

/-- Structure results at G. -/
structure MatrixStructure (G : Subgroup (GL n ℂ)) : Prop where
  -- Jordan decomposition.
  ssPart_mem {g} : g ∈ G → ssPart g ∈ G
  uPart_mem {g} : g ∈ G → uPart g ∈ G
  mem_component {g} : g ∈ G → IsUnip g → g ∈ zIdentityComponent G
  map_isSS {m : Type} [Fintype m] [DecidableEq m]
    (f : G →* GL m ℂ) (hf : Regular f) {g : G} :
    IsSS g.val.val → IsSS (f g).val
  map_isUnip {m : Type} [Fintype m] [DecidableEq m]
    (f : G →* GL m ℂ) (hf : Regular f) {g : G} :
    IsUnip g.val → IsUnip (f g)
  orbit_closed {g : GL n ℂ} (hg : g ∈ G) (hs : IsSS g.val) :
    ZClosed ((fun x => x * g * x⁻¹) '' (G : Set (GL n ℂ)))
  -- The unipotent radical.
  radical_closed : ZClosed (unipotentRadical G : Set (GL n ℂ))
  radical_normal : G ≤ Subgroup.normalizer (unipotentRadical G)
  radical_unipotent : Unipotent (unipotentRadical G)
  radical_definedOver {K : Type} [Field K] [Algebra K ℂ] :
    DefinedOver K (G : Set (GL n ℂ)) →
    DefinedOver K (unipotentRadical G : Set (GL n ℂ))
  radical_range {m : Type} [Fintype m] [DecidableEq m]
    (f : G →* GL m ℂ) (hf : Regular f) :
    unipotentRadical f.range = ((unipotentRadical G).subgroupOf G).map f
  radical_normal_subgroup {H : Subgroup (GL n ℂ)}
    (hH : ZClosed (H : Set (GL n ℂ))) (h : H ≤ G) (hn : G ≤ Subgroup.normalizer H) :
    unipotentRadical H = H ⊓ unipotentRadical G
  radical_component : unipotentRadical (zIdentityComponent G) = unipotentRadical G
  -- Reductivity criteria.
  reductive_iff : Reductive G ↔ unipotentRadical G = ⊥
  reductive_iff_taut : Reductive G ↔ (tautRep G).IsSemisimpleRepresentation
  reductive_of_complement {K : Type} [Field K] [Algebra K ℂ]
    (hK : DefinedOver K (G : Set (GL n ℂ)))
    (h : ∀ W : Submodule ℂ (n → ℂ), DefinedOver K (W : Set (n → ℂ)) →
      (∀ g ∈ G, ∀ v ∈ W, g.val *ᵥ v ∈ W) →
      ∃ W', IsCompl W W' ∧ (∀ g ∈ G, ∀ v ∈ W', g.val *ᵥ v ∈ W')) :
    Reductive G
  finite_of_trace (hr : Reductive G)
    (h : (range fun g : G => g.val.val.trace).Finite) : Finite G
  -- Levi subgroups.
  exists_levi {K : Type} [Field K] [Algebra K ℂ]
    (hK : DefinedOver K (G : Set (GL n ℂ))) :
    ∃ L, IsLevi G L ∧ DefinedOver K (L : Set (GL n ℂ))
  conj_into_levi {L H : Subgroup (GL n ℂ)} (hL : IsLevi G L)
    (hH : ZClosed (H : Set (GL n ℂ))) (h : H ≤ G) (hr : Reductive H) :
    ∃ u ∈ unipotentRadical G, ∀ g ∈ H, u * g * u⁻¹ ∈ L
  -- Semisimple lifts through unipotent kernels.
  conj_of_equal_image {m : Type} [Fintype m] [DecidableEq m]
    (f : G →* GL m ℂ) (hf : Regular f) (hu : ∀ g : G, f g = 1 → IsUnip g.val)
    {x y : G} (hx : IsSS x.val.val) (hy : IsSS y.val.val) (he : f x = f y) :
    ∃ u : G, f u = 1 ∧ u * x * u⁻¹ = y

/-- Assembly node. -/
class StructureTheory : Prop where
  theory {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} :
    ZClosed (G : Set (GL n ℂ)) → MatrixStructure G

theorem ZClosed.theory [StructureTheory] {G : Subgroup (GL n ℂ)}
    (hG : ZClosed (G : Set (GL n ℂ))) : MatrixStructure G :=
  StructureTheory.theory hG

namespace MatrixStructure
variable {m : Type} [Fintype m] [DecidableEq m] {G : Subgroup (GL n ℂ)}

theorem map_ssPart (T : MatrixStructure G)
    (f : G →* GL m ℂ) (hf : Regular f) (g : G) :
    f ⟨ssPart g.val, T.ssPart_mem g.prop⟩ = ssPart (f g) := by
  let s : G := ⟨_, T.ssPart_mem g.prop⟩
  let u : G := ⟨_, T.uPart_mem g.prop⟩
  have he : s * u = g := Subtype.ext (ssPart_mul_uPart g.val)
  have hc : Commute s u := Subtype.ext (commute_parts g.val)
  exact (jordan_unique (s := f s) (u := f u) (T.map_isSS f hf (isSS_ssPart _))
    (T.map_isUnip f hf (isUnip_uPart _)) (hc.map f)
    ((map_mul f s u).symm.trans (congrArg f he))).1.symm

theorem reductive_range_iff [StructureTheory] (T : MatrixStructure G)
    (f : G →* GL m ℂ) (hf : Regular f) (h : ZClosed (f.range : Set (GL m ℂ))) :
    Reductive f.range ↔ ∀ g : G, g.val ∈ unipotentRadical G → f g = 1 := by
  rw [h.theory.reductive_iff, T.radical_range f hf, ← le_bot_iff, Subgroup.map_le_iff_le_comap]
  exact ⟨fun h' g hg => @h' g hg, fun h' g hg => h' g hg⟩

end MatrixStructure

end OAI.NumberTheory.Transcendence.Groups
