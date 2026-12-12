module

public import OAI.NumberTheory.Transcendence.Groups.Lie.Nil
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.Group.Image
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Lie theory interface

* `TangentTheory`: dimensions, homomorphisms, subgroups, generation.
* `LieTheory` (includes `TangentTheory` and `StructureTheory`): additionally
  commutators, unipotent groups, reductive groups.

Both are assembly nodes. Main results are available as e.g.
`hG.lieAPI.lieOf_inf` or `hG.lieMore.lieOf_commutator`
for `hG : ZClosed (G : Set (GL n ℂ))`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

attribute [local instance 100] LieRing.ofAssociativeRing

open Matrix Function

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Derivative and dimension results at a closed matrix group. -/
structure MatrixLieAPI (G : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (G : Set (GL n ℂ))

  /-- Smoothness in characteristic zero. -/
  finrank_lieOf : Module.finrank ℂ (lieOf G) = zdim (G : Set (GL n ℂ))

  /-- Detect containment from Lie algebras. -/
  lieOf_le_iff {H : Subgroup (GL n ℂ)} (hH : ZClosed (H : Set (GL n ℂ))) :
    lieOf G ≤ lieOf H ↔ zIdentityComponent G ≤ H

  lieOf_bot_iff : lieOf G = ⊥ ↔ Finite G

  lieOf_inf {H : Subgroup (GL n ℂ)} (hH : ZClosed (H : Set (GL n ℂ))) :
    lieOf (G ⊓ H) = lieOf G ⊓ lieOf H

  /-- Lie algebra of preimage. -/
  mem_lieOf_preimage {m : Type} [Fintype m] [DecidableEq m]
    (f : G →* GL m ℂ) (hf : Regular f)
    {H : Subgroup (GL m ℂ)} (hH : ZClosed (H : Set (GL m ℂ))) (x : lieOf G) :
    x.val ∈ lieOf ((H.comap f).map G.subtype) ↔ lieMatrixMap f hf x ∈ lieOf H

  /-- Lie algebra generated additively by conjugates of Lie algebras of a
  generating family of connected subgroups. -/
  lieOf_le_of_generate {ι : Type} (H : ι → Subgroup (GL n ℂ))
    (hH : ∀ i, ZClosed (H i : Set (GL n ℂ)))
    (hc : ∀ i, ZConnected (H i : Set (GL n ℂ)))
    (he : zSubgroupClosure (⋃ i, (H i : Set (GL n ℂ))) = G)
    (P : Submodule ℂ (Matrix n n ℂ))
    (hp : ∀ i, ∀ g ∈ G, ∀ x ∈ lieOf (H i), g.val * x * (g⁻¹).val ∈ P) :
    (lieOf G).toSubmodule ≤ P

  /-- For connected groups, Lie-stable implies group-stable. -/
  repStable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hc : ZConnected (G : Set (GL n ℂ)))
    {ρ : Representation ℂ G V} (hr : CoeffRegular ρ) (P : Submodule ℂ V)
    (h : ∀ x : lieOf G, ∀ v ∈ P, lieDeriv ρ hr.vRegular x v ∈ P) :
    RepStable ρ P

  mem_lieOf_subgroupCenter (x : lieOf G) :
    x.val ∈ lieOf (subgroupCenter G) ↔ ∀ g, lieConj g x = x

  fixed {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hc : ZConnected (G : Set (GL n ℂ)))
    {ρ : Representation ℂ G V} (hr : CoeffRegular ρ) (v : V)
    (h : ∀ x : lieOf G, lieDeriv ρ hr.vRegular x v = 0) :
    ∀ g, ρ g v = v

/-- Basic Lie theory. -/
class TangentTheory : Prop where
  matrix {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (hG : ZClosed (G : Set (GL n ℂ))) :
    MatrixLieAPI G

  finrank_tangent {X : Type} [Preaffine X] [Affine X] [Group X]
    [RegularMul X] [RegularInv X] (x : X) :
    Module.finrank ℂ (ZTangent x) = zdim (Set.univ : Set X)

  dmap_surjective {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [Affine Y]
    [Group X] [RegularMul X] [RegularInv X] [Group Y] [RegularMul Y] [RegularInv Y]
    (f : X →* Y) (hf : Regular f) (hs : Surjective f) :
    Surjective (hf.dmapTo (map_one f))

  dmap_injective_iff {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [Affine Y]
    [Group X] [RegularMul X] [RegularInv X] [Group Y] [RegularMul Y] [RegularInv Y]
    (f : X →* Y) (hf : Regular f) :
    Injective (hf.dmapTo (map_one f)) ↔ Finite f.ker

  eq_of_dmap {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [Affine Y]
    [Group X] [RegularMul X] [RegularInv X] [Group Y] [RegularMul Y] [RegularInv Y]
    (hc : ZConnected (Set.univ : Set X)) (f g : X →* Y) (hf : Regular f) (hg : Regular g)
    (h : hf.dmapTo (map_one f) = hg.dmapTo (map_one g)) : f = g

  exists_zOpen {X Y : Type} [Preaffine X] [Affine X] [Preaffine Y] [Affine Y]
    [Group X] [RegularMul X] [RegularInv X]
    {f : X → Y} (hf : Regular f) (x : X) (hs : Surjective (hf.dmap x)) :
    ∃ s : Set Y, ZOpen s ∧ s.Nonempty ∧ s ⊆ Set.range f

/-- Further results (unipotent and reductive). -/
structure MatrixLieMore (G : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (G : Set (GL n ℂ))

  closed_commutator (hc : ZConnected (G : Set (GL n ℂ))) :
    ZClosed (SetLike.coe ⁅G, G⁆)

  connected_commutator (hc : ZConnected (G : Set (GL n ℂ))) :
    ZConnected (SetLike.coe ⁅G, G⁆)

  lieOf_commutator (hc : ZConnected (G : Set (GL n ℂ))) :
    (lieOf ⁅G, G⁆).toSubmodule =
      Submodule.span ℂ {z | ∃ x ∈ lieOf G, ∃ y ∈ lieOf G, ⁅x, y⁆ = z}

  /-- Exponentiate connected closed subgroups inside a unipotent group by Lie algebras.
  Since all closed subgroups there are connected, this classifies them. -/
  subgroup_of_lie (hu : Unipotent G) (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (h : L ≤ lieOf G) :
    ∃ H ≤ G, ZClosed (H : Set (GL n ℂ)) ∧ lieOf H = L

  connected_of_unipotent (hu : Unipotent G) : ZConnected (G : Set (GL n ℂ))

  lie_nilpotent (hu : Unipotent G) {x} (hx : x ∈ lieOf G) : IsNilpotent x

  nilLog_mul_sub_mem (hu : Unipotent G) {g h} (hg : g ∈ G) (hh : h ∈ G) :
    nilLog (g * h) - (nilLog g + nilLog h) ∈ lieOf ⁅G, G⁆

  eq_of_lie_sup_commutator (hu : Unipotent G) (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (h : L.toSubmodule ⊔ (lieOf ⁅G, G⁆).toSubmodule = (lieOf G).toSubmodule) :
    L = lieOf G

  /-- Levi projection with unipotent kernel. -/
  levi_proj {L : Subgroup (GL n ℂ)} (hL : IsLevi G L) :
    ∃ p : G →* L, Regular p ∧
      (∀ g, p (Subgroup.inclusion hL.le g) = g) ∧
      (∀ g : G, p g = 1 ↔ g.val ∈ unipotentRadical G)

  diagonalizable_center (hr : Reductive G) : Diagonalizable (subgroupCenter G)
  isSS_of_mem_center (hr : Reductive G) {g} (hg : g ∈ subgroupCenter G) : IsSS g.val

  mul_center_commutator (hr : Reductive G) (hc : ZConnected (G : Set (GL n ℂ)))
    {g} (hg : g ∈ G) :
    ∃ z ∈ zIdentityComponent (subgroupCenter G), ∃ x ∈ ⁅G, G⁆, z * x = g

  reductive_lie_span (hr : Reductive G) :
    (lieOf G).toSubmodule = Submodule.span ℂ
      {x | ∃ f : ℂˣ →* GL n ℂ, Regular f ∧ (∀ t, f t ∈ G) ∧ cocharDeriv f = x}

  trace_ext (hr : Reductive G) {x} (hx : x ∈ lieOf G)
    (h : ∀ y ∈ lieOf G, (x * y).trace = 0) :
    x = 0

  lie_span (P : Submodule ℂ (Matrix n n ℂ))
    (ha : ∀ f : ℂˣ →* GL n ℂ, Regular f → (∀ t, f t ∈ G) → cocharDeriv f ∈ P)
    (hb : ∀ f : Multiplicative ℂ →* GL n ℂ, Regular f → (∀ t, f t ∈ G) → additiveDeriv f ∈ P) :
    (lieOf G).toSubmodule ≤ P

/-- Lie and structure theory. -/
class LieTheory : Prop extends TangentTheory, StructureTheory where
  more {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (hG : ZClosed (G : Set (GL n ℂ))) :
    MatrixLieMore G

variable {G : Subgroup (GL n ℂ)}

theorem ZClosed.lieAPI [TangentTheory] (hG : ZClosed (G : Set (GL n ℂ))) :
    MatrixLieAPI G := TangentTheory.matrix hG

theorem ZClosed.lieMore [LieTheory] (hG : ZClosed (G : Set (GL n ℂ))) :
    MatrixLieMore G := LieTheory.more hG

/-! ## Some consequences -/

section Tangent

variable {X : Type} [Preaffine X]

theorem mem_lieOf_iff_deriv {f : X → GL n ℂ} (hf : Regular f)
    (hm : ∀ x, f x ∈ G) {x : X} (hx : f x = 1)
    (hs : Surjective ((hf.subtype_mk hm).dmapTo (show (⟨_,hm x⟩ : G) = 1 from Subtype.ext hx)))
    {a : Matrix n n ℂ} :
    a ∈ lieOf G ↔ ∃ D : ZTangent x, D.deriv (fun z => (f z).val) = a := by
  constructor
  · rintro ⟨E, rfl⟩
    obtain ⟨D, rfl⟩ := hs E
    refine ⟨D, ?_⟩
    rw [tangentMat_dmapTo]
  · rintro ⟨D, rfl⟩
    exact deriv_mem_lieOf hf hm hx D

theorem lieOf_eq_of_zOpen {H : Subgroup (GL n ℂ)} (h : H ≤ G)
    (hz : ZOpen (H.subgroupOf G : Set G)) :
    lieOf H = lieOf G := by
  refine le_antisymm (lieOf_mono h) ?_
  rintro _ ⟨D, rfl⟩
  obtain ⟨E, rfl⟩ := (hz.bijective_dmap_val (1 : H.subgroupOf G)).2 D
  rw [tangentMat_dmapTo]
  exact deriv_mem_lieOf regular_subtype_val.subtype_val (fun x => x.prop) rfl E

theorem lieOf_component (G : Subgroup (GL n ℂ)) :
    lieOf (zIdentityComponent G) = lieOf G :=
  lieOf_eq_of_zOpen (zIdentityComponent_le G) (zOpen_zIdentityComponent G)

variable [TangentTheory]

theorem Regular.exists_zOpen_of_surjective_dmap
    [Affine X] [Group X] [RegularMul X] [RegularInv X]
    {Y : Type} [Preaffine Y] [Affine Y]
    {f : X → Y} (hf : Regular f) (x : X) (hs : Surjective (hf.dmap x)) :
    ∃ s : Set Y, ZOpen s ∧ s.Nonempty ∧ s ⊆ Set.range f :=
  TangentTheory.exists_zOpen hf x hs

theorem mem_lieOf_range [Affine X] [Group X] [RegularMul X] [RegularInv X]
    (f : X →* GL n ℂ) (hf : Regular f) {a : Matrix n n ℂ} :
    a ∈ lieOf f.range ↔ ∃ D : ZTangent (1 : X), D.deriv (fun z => (f z).val) = a := by
  apply mem_lieOf_iff_deriv (G := f.range) hf (fun z => ⟨z, rfl⟩) (map_one f)
  have := hf.zClosed_monoidHom_range.affine_subgroup
  exact TangentTheory.dmap_surjective f.rangeRestrict _ f.rangeRestrict_surjective

end Tangent

namespace MatrixLieAPI

variable (T : MatrixLieAPI G)
include T

theorem le_iff_lieOf_le (hc : ZConnected (G : Set (GL n ℂ))) {H : Subgroup (GL n ℂ)}
    (hH : ZClosed (H : Set (GL n ℂ))) :
    G ≤ H ↔ lieOf G ≤ lieOf H := by
  rw [T.lieOf_le_iff hH, zConnected_iff_zIdentityComponent.mp hc]

theorem mem_lieOf_ker (f : G →* GL m ℂ) (hf : Regular f) (x : lieOf G) :
    x.val ∈ lieOf (f.ker.map G.subtype) ↔ lieMatrixMap f hf x = 0 := by
  have h := T.mem_lieOf_preimage f hf zClosed_subgroup_bot x
  rw [lieOf_bot] at h
  exact h

variable {H : Subgroup (GL m ℂ)}

theorem mem_lieOf_ker_iff_lieMap (f : G →* H) (hf : Regular f) (x : lieOf G) :
    x.val ∈ lieOf (f.ker.map G.subtype) ↔ lieMap f hf x = 0 := by
  have he : f.ker = (H.subtype.comp f).ker := by ext g; simp
  rw [he, T.mem_lieOf_ker (H.subtype.comp f) hf.subtype_val x, lieMatrixMap_subtype_comp _ hf]
  exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩

variable [TangentTheory]

theorem range_lieMatrixMap (f : G →* GL m ℂ) (hf : Regular f) :
    (lieMatrixMap f hf).range = lieOf f.range := by
  have := T.closed.affine_subgroup
  ext a
  rw [mem_lieOf_range _ hf]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(tangentLie G).symm x, rfl⟩
  · rintro ⟨D, rfl⟩
    exact ⟨tangentLie G D, lieMatrixMap_tangentLie f hf D⟩

theorem lieMap_surjective (hH : ZClosed (H : Set (GL m ℂ)))
    (f : G →* H) (hf : Regular f) (hs : Surjective f) :
    Surjective (lieMap f hf) := by
  have := T.closed.affine_subgroup
  have := hH.affine_subgroup
  intro x
  obtain ⟨D, rfl⟩ := (tangentLie H).surjective x
  obtain ⟨E, rfl⟩ := TangentTheory.dmap_surjective f hf hs D
  exact ⟨_, lieMap_tangentLie _ _ _⟩

theorem lieMap_injective_iff (hH : ZClosed (H : Set (GL m ℂ)))
    (f : G →* H) (hf : Regular f) :
    Injective (lieMap f hf) ↔ Finite f.ker := by
  have := T.closed.affine_subgroup
  have := hH.affine_subgroup
  rw [← TangentTheory.dmap_injective_iff _ hf]
  simp only [Injective, (tangentLie G).surjective.forall, lieMap_tangentLie,
    EmbeddingLike.apply_eq_iff_eq]

theorem eq_of_lieMap (hc : ZConnected (G : Set (GL n ℂ)))
    (hH : ZClosed (H : Set (GL m ℂ)))
    (f g : G →* H) (hf : Regular f) (hg : Regular g)
    (he : lieMap f hf = lieMap g hg) : f = g := by
  have := T.closed.affine_subgroup
  have := hH.affine_subgroup
  apply TangentTheory.eq_of_dmap hc.univ_subgroup f g hf hg
  apply LinearMap.ext
  intro D
  apply (tangentLie H).injective
  rw [← lieMap_tangentLie, ← lieMap_tangentLie, he]

omit T in
theorem range_le_of_deriv {X : Type} [Preaffine X] [Affine X] [Group X]
    [RegularMul X] [RegularInv X] (hc : ZConnected (Set.univ : Set X))
    (hG : ZClosed (G : Set (GL n ℂ)))
    (f : X →* GL n ℂ) (hf : Regular f)
    (hd : ∀ D : ZTangent (1 : X), D.deriv (fun x => (f x).val) ∈ lieOf G) :
    f.range ≤ G := by
  rw [hf.zClosed_monoidHom_range.lieAPI.le_iff_lieOf_le
    (hf.zConnected_monoidHom_range hc) hG]
  intro a ha
  obtain ⟨D, rfl⟩ := (mem_lieOf_range f hf).mp ha
  exact hd D

theorem cochar_mem (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (hd : cocharDeriv f ∈ lieOf G) (t : ℂˣ) : f t ∈ G := by
  refine range_le_of_deriv ?_ T.closed f hf ?_ ⟨t, rfl⟩
  · exact zIrreducible_univ_units.zConnected
  · intro D
    rw [D.eq_smul_unitsDir, ZTangent.smul_deriv]
    exact (lieOf G).smul_mem _ hd

theorem additive_mem (f : Multiplicative ℂ →* GL n ℂ) (hf : Regular f)
    (hd : additiveDeriv f ∈ lieOf G) (t : Multiplicative ℂ) : f t ∈ G := by
  refine range_le_of_deriv zIrreducible_univ_additive.zConnected T.closed f hf ?_ ⟨t, rfl⟩
  intro D
  rw [D.eq_smul_additiveDir, ZTangent.smul_deriv]
  exact (lieOf G).smul_mem _ hd

theorem nilExp_mem {x : Matrix n n ℂ} (hx : IsNilpotent x) (h : x ∈ lieOf G) :
    nilExp x ∈ G := by
  rw [← nilExpHom_ofAdd_one hx]
  exact T.additive_mem _ (regular_nilExpHom hx) (by rwa [additiveDeriv_nilExpHom]) _

theorem nilExp_mem_iff {x : Matrix n n ℂ} (hx : IsNilpotent x) :
    nilExp x ∈ G ↔ x ∈ lieOf G :=
  ⟨T.closed.mem_lieOf_of_nilExp_mem hx, T.nilExp_mem hx⟩

theorem nilLog_mem_iff {g : GL n ℂ} (hu : IsUnip g) :
    nilLog g ∈ lieOf G ↔ g ∈ G := by
  rw [← T.nilExp_mem_iff (isNilpotent_nilLog hu), nilExp_nilLog hu]

theorem lieMatrixMap_nilpotent (f : G →* GL m ℂ) (hf : Regular f)
    {x : lieOf G} (hx : IsNilpotent x.val) :
    IsNilpotent (lieMatrixMap f hf x) :=
  (T.closed.map_nilExp f hf x hx (T.nilExp_mem hx x.prop)).1

/-- In a group generated by cocharacters the conjugate derivatives span. -/
theorem lieOf_le_of_cochar {ι : Type} (f : ι → ℂˣ →* GL n ℂ)
    (hf : ∀ i, Regular (f i))
    (he : zSubgroupClosure (⋃ i, Set.range (f i)) = G)
    (P : Submodule ℂ (Matrix n n ℂ))
    (hp : ∀ i, ∀ g ∈ G, g.val * cocharDeriv (f i) * (g⁻¹).val ∈ P) :
    (lieOf G).toSubmodule ≤ P := by
  refine T.lieOf_le_of_generate (fun i => (f i).range)
    (fun i => (hf i).zClosed_monoidHom_range)
    (fun i => (hf i).zConnected_monoidHom_range zIrreducible_univ_units.zConnected) he P ?_
  intro i g hg x hx
  obtain ⟨D, rfl⟩ := (mem_lieOf_range _ (hf i)).mp hx
  rw [D.eq_smul_unitsDir, ZTangent.smul_deriv, mul_smul_comm, smul_mul_assoc]
  exact P.smul_mem _ (hp i g hg)

end MatrixLieAPI

theorem LieTheory.cochar_mem [TangentTheory] (hG : ZClosed (G : Set (GL n ℂ)))
    (f : ℂˣ →* GL n ℂ) (hf : Regular f)
    (hd : cocharDeriv f ∈ lieOf G) (t : ℂˣ) : f t ∈ G :=
  hG.lieAPI.cochar_mem f hf hd t

namespace MatrixLieMore

variable (T : MatrixLieMore G)
include T

/-- For connected reductive groups, characters detected on the connected center
(even without regularity). -/
theorem eq_one_of_center (hr : Reductive G) (hc : ZConnected (G : Set (GL n ℂ)))
    {A : Type*} [CommGroup A] (χ : G →* A)
    (h : ∀ g : G, g.val ∈ zIdentityComponent (subgroupCenter G) → χ g = 1) :
    χ = 1 := by
  have hk : commutator G ≤ χ.ker := by
    change commutator G ≤ (⊥ : Subgroup A).comap χ
    rw [← Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.map_commutator]
    exact le_trans (Subgroup.commutator_mono le_top le_top) (commutator_eq_bot A).le
  refine MonoidHom.ext fun g => ?_
  obtain ⟨z, hz, x, hx, he⟩ := T.mul_center_commutator hr hc g.prop
  let z' : G := ⟨z, subgroupCenter_le G (zIdentityComponent_le _ hz)⟩
  rw [← Subgroup.map_subtype_commutator] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  rw [← show z' * x' = g from Subtype.ext he, map_mul, h z' hz,
    show χ x' = 1 from hk hx', mul_one]
  rfl

/-- Logarithm identifies a unipotent group with its Lie algebra as varieties. -/
def logEquiv [TangentTheory] (hu : Unipotent G) :
    G ≃ lieOf G where
  toFun g := ⟨nilLog g.val, T.closed.nilLog_mem g.prop (hu g.prop)⟩
  invFun x := ⟨nilExp x.val, T.closed.lieAPI.nilExp_mem (T.lie_nilpotent hu x.prop) x.prop⟩
  left_inv g := Subtype.ext (nilExp_nilLog (hu g.prop))
  right_inv x := Subtype.ext (nilLog_nilExp (T.lie_nilpotent hu x.prop))

section
variable [TangentTheory]

@[simp]
theorem coe_logEquiv (hu : Unipotent G) (g : G) :
    (T.logEquiv hu g).val = nilLog g.val := rfl

@[simp]
theorem coe_logEquiv_symm (hu : Unipotent G) (x : lieOf G) :
    ((T.logEquiv hu).symm x).val = nilExp x.val := rfl

theorem regular_logEquiv (hu : Unipotent G) : Regular (T.logEquiv hu) :=
  regular_subtype_val.toNilLog.subtype_mk _

theorem regular_logEquiv_symm (hu : Unipotent G) : Regular (T.logEquiv hu).symm :=
  (regular_subtype_val.toNilExp (fun x => T.lie_nilpotent hu x.prop)).subtype_mk _

theorem logEquiv_map {H : Subgroup (GL m ℂ)} (T' : MatrixLieMore H)
    (hu : Unipotent G) (hu' : Unipotent H)
    (f : G →* H) (hf : Regular f) (g : G) :
    T'.logEquiv hu' (f g) = lieMap f hf (T.logEquiv hu g) :=
  Subtype.ext (T.closed.lieMap_nilLog f hf g (hu g.prop)).symm

omit [TangentTheory] in
/-- Scalar functionals killing commutators induce additive characters. -/
theorem apply_nilLog_mul (hu : Unipotent G) (l : Module.Dual ℂ (Matrix n n ℂ))
    (h : ∀ x ∈ lieOf G, ∀ y ∈ lieOf G, l ⁅x, y⁆ = 0)
    {g g' : GL n ℂ} (hg : g ∈ G) (hg' : g' ∈ G) :
    l (nilLog (g * g')) = l (nilLog g) + l (nilLog g') := by
  have h' : (lieOf ⁅G, G⁆).toSubmodule ≤ LinearMap.ker l := by
    rw [T.lieOf_commutator (T.connected_of_unipotent hu), Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact h x hx y hy
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  exact h' (T.nilLog_mul_sub_mem hu hg hg')

end

end MatrixLieMore

namespace IsLevi

variable [LieTheory] (hG : ZClosed (G : Set (GL n ℂ)))
variable {L : Subgroup (GL n ℂ)} (hL : IsLevi G L)
include hG hL

/-- Quotient by the unipotent radical, presented via a Levi subgroup. -/
def proj : G →* L :=
  (hG.lieMore.levi_proj hL).choose

theorem regular_proj : Regular (hL.proj hG) :=
  (hG.lieMore.levi_proj hL).choose_spec.1

@[simp]
theorem proj_inclusion (l : L) :
    hL.proj hG (Subgroup.inclusion hL.le l) = l :=
  (hG.lieMore.levi_proj hL).choose_spec.2.1 l

theorem proj_eq_one_iff (g : G) :
    hL.proj hG g = 1 ↔ g.val ∈ unipotentRadical G :=
  (hG.lieMore.levi_proj hL).choose_spec.2.2 g

theorem proj_eq_iff (g : G) (l : L) :
    hL.proj hG g = l ↔ l.val⁻¹ * g.val ∈ unipotentRadical G := by
  rw [eq_comm, ← inv_mul_eq_one]
  conv_lhs => lhs; lhs; rw [← hL.proj_inclusion hG l]
  rw [← map_inv, ← map_mul, proj_eq_one_iff]
  rfl

/-- Levi decomposition as a product variety, Levi factor first. -/
def decomp : G ≃ L × (unipotentRadical G) where
  toFun g := (hL.proj hG g, ⟨_, (hL.proj_eq_iff hG g _).mp rfl⟩)
  invFun p := ⟨p.1.val * p.2.val,
    mul_mem (hL.le p.1.prop) (unipotentRadical_le G p.2.prop)⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv p := by
    let g : G := ⟨p.1.val * p.2.val,
      mul_mem (hL.le p.1.prop) (unipotentRadical_le G p.2.prop)⟩
    have he : p.1.val⁻¹ * g.val = p.2.val := inv_mul_cancel_left _ _
    have hh : hL.proj hG g = p.1 := by
      rw [hL.proj_eq_iff hG g p.1, he]
      exact p.2.prop
    refine Prod.ext hh (Subtype.ext ?_)
    change (hL.proj hG g).val⁻¹ * g.val = p.2.val
    rw [hh, he]

theorem decomp_fst (g : G) : (hL.decomp hG g).1 = hL.proj hG g := rfl

@[simp]
theorem decomp_symm (p : L × (unipotentRadical G)) :
    ((hL.decomp hG).symm p).val = p.1.val * p.2.val := rfl

theorem regular_decomp : Regular (hL.decomp hG) :=
  (hL.regular_proj hG).prodMk
    (((hL.regular_proj hG).subtype_val.inv.mul regular_subtype_val).subtype_mk _)

theorem regular_decomp_symm : Regular (hL.decomp hG).symm :=
  (regular_fst.subtype_val.mul regular_snd.subtype_val).subtype_mk _

theorem rationalOn_proj {K : Type} [Field K] [Algebra K ℂ]
    (h : DefinedOver K (G : Set (GL n ℂ)))
    (hl : DefinedOver K (L : Set (GL n ℂ))) :
    RationalOn K (fun g => (hL.proj hG g).val) := by
  intro σ hs g hg hg'
  let l := hL.proj hG ⟨g,hg⟩
  symm
  change _ = twist σ l.val
  have he : hL.proj hG ⟨_,hg'⟩ = (⟨_, hl σ hs l.prop⟩ : L) := by
    rw [proj_eq_iff]
    change (twist σ l.val)⁻¹ * twist σ g ∈ _
    rw [← twist_inv, ← twist_mul]
    exact hG.theory.radical_definedOver h σ hs
      ((hL.proj_eq_iff hG ⟨g,hg⟩ l).mp rfl)
  exact congrArg Subtype.val he

end IsLevi

end OAI.NumberTheory.Transcendence.Groups
