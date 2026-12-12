module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular
public import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Topology of algebraic groups

* Zariski closure of subgroups.
* Identity component. In finite type, it is relatively open of finite index
  and equals the unique irreducible component through 1.
* Constructible subgroups are closed.

Many results here do not require affineness or closedness. This supports
applications to closures of images of Galois representations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

attribute [local instance high] zariski

variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable {G H : Subgroup X} {s : Set X}

/-! ## Closed and open subgroups -/

@[simp] theorem zClosed_subgroup_top : ZClosed ((⊤ : Subgroup X) : Set X) :=
  zClosed_univ

@[simp] theorem zClosed_subgroup_bot [ZSeparated X] : ZClosed ((⊥ : Subgroup X) : Set X) :=
  zClosed_singleton

theorem ZClosed.comap {H : Subgroup Y} (hH : ZClosed (H : Set Y))
    {f : X →* Y} (hf : Regular f) :
    ZClosed (H.comap f : Set X) :=
  hH.preimage hf

theorem Regular.zClosed_ker [ZSeparated Y] {f : X →* Y} (hf : Regular f) :
    ZClosed (f.ker : Set X) :=
  hf.zClosed_eq regular_const

theorem ZClosed.inf (hG : ZClosed (G : Set X)) (hH : ZClosed (H : Set X)) :
    ZClosed ((G ⊓ H : Subgroup X) : Set X) :=
  hG.inter hH

theorem zClosed_iInf {ι : Sort*} {G : ι → Subgroup X} (h : ∀ i, ZClosed (G i : Set X)) :
    ZClosed ((⨅ i, G i : Subgroup X) : Set X) := by
  rw [Subgroup.coe_iInf]
  exact zClosed_iInter h

theorem ZClosed.subgroupOf (hG : ZClosed (G : Set X)) (H : Subgroup X) :
    ZClosed (G.subgroupOf H : Set H) :=
  hG.comap (regular_subgroup_subtype H)

theorem ZClosed.map_subtype (hG : ZClosed (G : Set X)) {H : Subgroup G}
    (hH : ZClosed (H : Set G)) :
    ZClosed (H.map G.subtype : Set X) :=
  hG.image_val hH

theorem ZClosed.of_subgroupOf (hH : ZClosed (H : Set X)) (h : G ≤ H)
    (hG : ZClosed (G.subgroupOf H : Set H)) :
    ZClosed (G : Set X) := by
  rw [← Subgroup.map_subgroupOf_eq_of_le h]
  exact hH.map_subtype hG

theorem ZClosed.prod_subgroup (hG : ZClosed (G : Set X)) {H : Subgroup Y}
    (hH : ZClosed (H : Set Y)) :
    ZClosed (G.prod H : Set (X × Y)) :=
  hG.prod hH

theorem ZClosed.affine_subgroup [Affine X] (hG : ZClosed (G : Set X)) : Affine G :=
  hG.affine

theorem affine_subgroup_iff [Affine X] :
    Affine G ↔ ZClosed (G : Set X) :=
  affine_iff_zClosed

@[local instance] private theorem sepCont [RegularMul X] : SeparatelyContinuousMul X where
  continuous_const_mul := (regular_const.mul regular_id').continuous
  continuous_mul_const := (regular_id'.mul regular_const).continuous

section

variable [RegularMul X]

theorem ZOpen.zClosed_subgroup (hG : ZOpen (G : Set X)) : ZClosed (G : Set X) :=
  G.isClosed_of_isOpen hG

theorem ZOpen.zOpen_subgroup (hs : ZOpen s) (hn : s.Nonempty) (h : s ⊆ G) :
    ZOpen (G : Set X) := by
  obtain ⟨_, hx⟩ := hn
  exact G.isOpen_of_mem_nhds (Filter.mem_of_superset (hs.isOpen.mem_nhds hx) h)

theorem ZOpen.subgroup_mono (hG : ZOpen (G : Set X)) (h : G ≤ H) :
    ZOpen (H : Set X) :=
  hG.zOpen_subgroup ⟨_, G.one_mem⟩ h

theorem ZClosed.zOpen_of_finiteIndex (hG : ZClosed (G : Set X)) [G.FiniteIndex] :
    ZOpen (G : Set X) :=
  G.isOpen_of_isClosed_of_finiteIndex hG

theorem ZOpen.finiteIndex [ZFiniteType X] (hG : ZOpen (G : Set X)) : G.FiniteIndex :=
  Subgroup.finiteIndex_iff_finite_quotient.mpr (G.quotient_finite_of_isOpen hG)

theorem zOpen_subgroup_iff [ZFiniteType X] :
    ZOpen (G : Set X) ↔ ZClosed (G : Set X) ∧ G.FiniteIndex :=
  ⟨fun h => ⟨h.zClosed_subgroup, h.finiteIndex⟩,
    fun ⟨h, _⟩ => h.zOpen_of_finiteIndex⟩

end

/-! ## Zariski closure -/

theorem zSubgroupClosure_le_iff (hG : ZClosed (G : Set X)) :
    zSubgroupClosure s ≤ G ↔ s ⊆ G :=
  ⟨fun h => (subset_zSubgroupClosure s).trans h, fun h => zSubgroupClosure_minimal h hG⟩

theorem zClosure_subset_zSubgroupClosure (s : Set X) :
    zClosure s ⊆ zSubgroupClosure s :=
  zClosure_minimal (subset_zSubgroupClosure s) (zClosed_zSubgroupClosure s)

theorem closure_le_zSubgroupClosure (s : Set X) :
    Subgroup.closure s ≤ zSubgroupClosure s :=
  (Subgroup.closure_le _).mpr (subset_zSubgroupClosure s)

@[simp] theorem zSubgroupClosure_zClosure (s : Set X) :
    zSubgroupClosure (zClosure s) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (zClosure_subset_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono subset_zClosure)

@[simp] theorem zSubgroupClosure_closure (s : Set X) :
    zSubgroupClosure (Subgroup.closure s : Set X) = zSubgroupClosure s :=
  le_antisymm (zSubgroupClosure_minimal (closure_le_zSubgroupClosure s)
    (zClosed_zSubgroupClosure s)) (zSubgroupClosure_mono Subgroup.subset_closure)

@[simp] theorem zSubgroupClosure_zSubgroupClosure (s : Set X) :
    zSubgroupClosure (zSubgroupClosure s : Set X) = zSubgroupClosure s :=
  (zClosed_zSubgroupClosure s).zSubgroupClosure_eq

theorem Regular.mapsTo_zSubgroupClosure {t : Set Y} {f : X →* Y}
    (hf : Regular f) (h : MapsTo f s t) :
    MapsTo f (zSubgroupClosure s) (zSubgroupClosure t) :=
  (zSubgroupClosure_le_iff ((zClosed_zSubgroupClosure t).comap hf)).mpr
    (fun _ hx => subset_zSubgroupClosure t (h hx))

theorem Regular.map_zSubgroupClosure_le {f : X →* Y} (hf : Regular f) (s : Set X) :
    (zSubgroupClosure s).map f ≤ zSubgroupClosure (f '' s) :=
  (hf.mapsTo_zSubgroupClosure (mapsTo_image _ _)).image_subset

instance [Affine X] (s : Set X) : Affine (zSubgroupClosure s) :=
  (zClosed_zSubgroupClosure s).affine_subgroup

theorem mul_mem_zClosure [RegularMul X] {x y : X} (hx : x ∈ zClosure (G : Set X))
    (hy : y ∈ zClosure (G : Set X)) :
    x * y ∈ zClosure (G : Set X) := by
  have hm : MapsTo (fun p => p.1 * p.2) ((G : Set X) ×ˢ G) G := fun _ h => G.mul_mem h.1 h.2
  exact regular_mul.mapsTo_zClosure hm (show (x, y) ∈ _ by rw [zClosure_prod]; exact ⟨hx, hy⟩)

theorem inv_mem_zClosure [RegularInv X] {x : X} (hx : x ∈ zClosure (G : Set X)) :
    x⁻¹ ∈ zClosure (G : Set X) :=
  regular_inv.mapsTo_zClosure (fun _ => G.inv_mem) hx

section

variable [RegularMul X] [RegularInv X]

/-- Zariski closure of a subgroup is a subgroup. -/
theorem coe_zSubgroupClosure (G : Subgroup X) :
    (zSubgroupClosure (G : Set X) : Set X) = zClosure (G : Set X) := by
  let H : Subgroup X :=
    { carrier := zClosure (G : Set X)
      one_mem' := subset_zClosure G.one_mem
      mul_mem' := mul_mem_zClosure
      inv_mem' := inv_mem_zClosure }
  have hH : ZClosed (H : Set X) := zClosed_zClosure
  exact Subset.antisymm ((zSubgroupClosure_le_iff hH).mpr subset_zClosure)
    (zClosure_subset_zSubgroupClosure _)

theorem mem_zSubgroupClosure {x : X} :
    x ∈ zSubgroupClosure (G : Set X) ↔ x ∈ zClosure (G : Set X) :=
  Set.ext_iff.mp (coe_zSubgroupClosure G) x

theorem coe_zSubgroupClosure_eq (s : Set X) :
    (zSubgroupClosure s : Set X) = zClosure (Subgroup.closure s : Set X) := by
  rw [← coe_zSubgroupClosure, zSubgroupClosure_closure]

theorem zClosure_range_zSubgroupClosure (G : Subgroup X) :
    zClosure (range (Subgroup.inclusion
      (show G ≤ zSubgroupClosure (G : Set X) from subset_zSubgroupClosure _))) = univ :=
  zClosure_range_inclusion_eq_univ (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))

open scoped Pointwise in
theorem ZConstructible.mul_self_eq_subgroup [ZFiniteType X] (hs : ZConstructible s)
    (h : s ⊆ G) (hd : (G : Set X) ⊆ zClosure s) : s * s = (G : Set X) := by
  apply Subset.antisymm (Set.mul_subset_iff.mpr (fun _ hx _ hy => G.mul_mem (h hx) (h hy)))
  obtain ⟨U, hU, hsU, hdU⟩ := hs.exists_relative_dense_open h hd
  obtain ⟨u, hu⟩ := zClosure_nonempty.mp ⟨_, hdU G.one_mem⟩
  intro x hx
  have ho : ZOpen {y | y⁻¹ * x ∈ U} := hU.preimage (regular_inv.mul regular_const)
  have he : (x * u⁻¹)⁻¹ * x = u := by simp
  obtain ⟨y, hy, hys⟩ := zClosure_nonempty.mp ⟨_, ho.inter_zClosure
    ⟨show (x * u⁻¹)⁻¹ * x ∈ U from he.symm ▸ hu.2, hd (G.mul_mem hx (G.inv_mem hu.1))⟩⟩
  exact ⟨y, hys, _, hsU ⟨G.mul_mem (G.inv_mem (h hys)) hx, hy⟩, mul_inv_cancel_left ..⟩

open scoped Pointwise in
theorem ZConstructible.zClosed_subgroup [ZFiniteType X] (hG : ZConstructible (G : Set X)) :
    ZClosed (G : Set X) := by
  have h := hG.mul_self_eq_subgroup (subset_zSubgroupClosure _)
    (subset_of_eq (coe_zSubgroupClosure G))
  have h' : (G : Set X) = _ := G.toSubmonoid.coe_mul_self_eq.symm.trans h
  rw [h']
  exact zClosed_zSubgroupClosure _

end

/-! ## Connectedness -/

theorem zConnected_subgroup_iff :
    ZConnected (univ : Set G) ↔ ZConnected (G : Set X) := by
  rw [← zInducing_subtype_val.zConnected_image, image_univ]
  simp

theorem ZConnected.univ_subgroup (hG : ZConnected (G : Set X)) :
    ZConnected (univ : Set G) :=
  zConnected_subgroup_iff.mpr hG

theorem ZConnected.map (hG : ZConnected (G : Set X)) {f : X →* Y} (hf : Regular f) :
    ZConnected (G.map f : Set Y) :=
  hG.image hf

theorem Regular.zConnected_monoidHom_range {f : X →* Y} (hf : Regular f)
    (h : ZConnected (univ : Set X)) : ZConnected (f.range : Set Y) := by
  change ZConnected (range f)
  rw [← image_univ]
  exact h.image hf

theorem Regular.zConnected_range_subgroup {f : G →* Y} (hf : Regular f)
    (hG : ZConnected (G : Set X)) : ZConnected (f.range : Set Y) :=
  hf.zConnected_monoidHom_range hG.univ_subgroup

theorem ZConnected.subgroupOf (hG : ZConnected (G : Set X)) (h : G ≤ H) :
    ZConnected (G.subgroupOf H : Set H) :=
  zInducing_subtype_val.zConnected_image.mp (show ZConnected ((G.subgroupOf H).map H.subtype : Set X)
    from (Subgroup.map_subgroupOf_eq_of_le h).symm ▸ hG)

theorem ZOpen.zConnected_le [RegularMul X] (hH : ZOpen (H : Set X))
    (hG : ZConnected (G : Set X)) : G ≤ H :=
  hG.isConnected.isPreconnected.subset_isClopen
    ⟨hH.zClosed_subgroup, hH⟩ ⟨_, G.one_mem, H.one_mem⟩

section

variable [RegularMul X] [RegularInv X]

private theorem subgroup_of_maximal {P : Set X → Prop}
    (hs1 : 1 ∈ s) (hs : s ⊆ G)
    (hmax : ∀ t, P t → t ⊆ G → s ⊆ t → t ⊆ s)
    (hP : ∀ {f : X × X → X}, Regular f → P (f '' (s ×ˢ s))) :
    ∃ H : Subgroup X, (H : Set X) = s := by
  have h := hmax _ (hP (regular_fst.mul regular_snd.inv))
    (image_subset_iff.mpr (fun _ h => G.mul_mem (hs h.1) (G.inv_mem (hs h.2))))
    (fun x hx => ⟨(x, 1), ⟨hx, hs1⟩, by simp⟩)
  exact ⟨Subgroup.ofDiv s ⟨_, hs1⟩ (fun x hx y hy => h ⟨(x, y), ⟨hx, hy⟩, rfl⟩), rfl⟩

theorem coe_zIdentityComponent (G : Subgroup X) :
    (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) 1 := by
  have h1 : 1 ∈ connectedComponentIn (G : Set X) 1 := mem_connectedComponentIn G.one_mem
  have hc : ZConnected (connectedComponentIn (G : Set X) 1) :=
    ⟨⟨_, h1⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨H, hH⟩ := subgroup_of_maximal (P := ZConnected) h1 (connectedComponentIn_subset ..)
    (fun _ ht h h' => ht.isConnected.isPreconnected.subset_connectedComponentIn (h' h1) h)
    (fun hf => (hc.prod hc).image hf)
  rw [zIdentityComponent, ← hH, Subgroup.closure_eq]

theorem zConnected_zIdentityComponent (G : Subgroup X) :
    ZConnected (zIdentityComponent G : Set X) := by
  rw [coe_zIdentityComponent]
  exact ⟨⟨1, mem_connectedComponentIn G.one_mem⟩, isPreconnected_connectedComponentIn⟩

@[simp] theorem zIdentityComponent_zIdentityComponent (G : Subgroup X) :
    zIdentityComponent (zIdentityComponent G) = zIdentityComponent G :=
  (zConnected_zIdentityComponent G).zIdentityComponent_eq

theorem zConnected_iff_zIdentityComponent :
    ZConnected (G : Set X) ↔ zIdentityComponent G = G :=
  ⟨ZConnected.zIdentityComponent_eq, fun h => h ▸ zConnected_zIdentityComponent G⟩

theorem zConnected_iff_le_zIdentityComponent :
    ZConnected (G : Set X) ↔ G ≤ zIdentityComponent G :=
  zConnected_iff_zIdentityComponent.trans ⟨le_of_eq ∘ Eq.symm, le_antisymm (zIdentityComponent_le G)⟩

theorem ZClosed.zIdentityComponent (hG : ZClosed (G : Set X)) :
    ZClosed (zIdentityComponent G : Set X) := by
  let s : Set X := Groups.zIdentityComponent G
  have hs : zClosure s ⊆ G := zClosure_minimal (zIdentityComponent_le G) hG
  have h : zClosure s = s :=
    Subset.antisymm ((zConnected_zIdentityComponent G).zClosure.subset_zIdentityComponent hs
      (subset_zClosure (Groups.zIdentityComponent G).one_mem)) subset_zClosure
  exact (show ZClosed s from h ▸ zClosed_zClosure)

theorem ZConnected.subgroup_closure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (Subgroup.closure s : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr ((Subgroup.closure_le _).mpr
    (hs.subset_zIdentityComponent Subgroup.subset_closure h1))

theorem ZConnected.zSubgroupClosure (hs : ZConnected s) (h1 : 1 ∈ s) :
    ZConnected (zSubgroupClosure s : Set X) := by
  rw [coe_zSubgroupClosure_eq]
  exact (hs.subgroup_closure h1).zClosure

theorem zConnected_iSup {ι : Sort*} {G : ι → Subgroup X}
    (h : ∀ i, ZConnected (G i : Set X)) :
    ZConnected ((⨆ i, G i : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr (iSup_le fun i => (h i).le_zIdentityComponent (le_iSup _ i))

theorem ZConnected.sup (hG : ZConnected (G : Set X)) (hH : ZConnected (H : Set X)) :
    ZConnected ((G ⊔ H : Subgroup X) : Set X) :=
  zConnected_iff_le_zIdentityComponent.mpr
    (sup_le (hG.le_zIdentityComponent le_sup_left) (hH.le_zIdentityComponent le_sup_right))

theorem zIdentityComponent_eq_of_le (h : G ≤ H) (h' : zIdentityComponent H ≤ G) :
    zIdentityComponent G = zIdentityComponent H :=
  le_antisymm (zIdentityComponent_mono h) ((zConnected_zIdentityComponent H).le_zIdentityComponent h')

theorem Regular.map_zIdentityComponent_le {f : X →* Y} (hf : Regular f) (G : Subgroup X) :
    (zIdentityComponent G).map f ≤ zIdentityComponent (G.map f) :=
  ((zConnected_zIdentityComponent G).map hf).le_zIdentityComponent
    (Subgroup.map_mono (zIdentityComponent_le G))

theorem zIdentityComponent_subgroupOf (h : G ≤ H) :
    zIdentityComponent (G.subgroupOf H) = (zIdentityComponent G).subgroupOf H := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mp
    simpa only [Subgroup.map_subgroupOf_eq_of_le h] using
      (regular_subgroup_subtype H).map_zIdentityComponent_le (G.subgroupOf H)
  · exact ((zConnected_zIdentityComponent G).subgroupOf
      ((zIdentityComponent_le G).trans h)).le_zIdentityComponent
      (Subgroup.comap_mono (zIdentityComponent_le G))

theorem zIdentityComponent_top (G : Subgroup X) :
    zIdentityComponent (⊤ : Subgroup G) = (zIdentityComponent G).subgroupOf G := by
  simpa using zIdentityComponent_subgroupOf (le_refl G)

theorem Regular.map_zIdentityComponent_le_range {f : G →* Y} (hf : Regular f) :
    ((zIdentityComponent G).subgroupOf G).map f ≤ zIdentityComponent f.range := by
  simpa [zIdentityComponent_top, MonoidHom.range_eq_map] using hf.map_zIdentityComponent_le ⊤

theorem ZOpen.zIdentityComponent_le (h : ZOpen (G.subgroupOf H : Set H)) :
    zIdentityComponent H ≤ G :=
  fun x hx => h.zConnected_le
    ((zConnected_zIdentityComponent H).subgroupOf (Groups.zIdentityComponent_le H))
    (show (⟨x, Groups.zIdentityComponent_le H hx⟩ : H) ∈ _ from hx)

theorem ZClosed.zIdentityComponent_le (hG : ZClosed (G : Set X))
    (hf : G.relIndex H ≠ 0) :
    Groups.zIdentityComponent H ≤ G := by
  have : (G.subgroupOf H).FiniteIndex := Subgroup.finiteIndex_iff.mpr hf
  exact (hG.subgroupOf H).zOpen_of_finiteIndex.zIdentityComponent_le

end

/-! ## Irreducible components -/

section

variable [RegularMul X] [RegularInv X] [ZFiniteType X]

/-- Any irreducible component through 1 is the identity component. -/
theorem ZIsComponent.eq_zIdentityComponent (hs : ZIsComponent s (G : Set X)) (h1 : 1 ∈ s) :
    s = (zIdentityComponent G : Set X) := by
  obtain ⟨H, rfl⟩ := subgroup_of_maximal h1 hs.subset (fun _ ht => hs.maximal ht)
    (fun hf => (hs.irreducible.prod hs.irreducible).image hf)
  apply Subset.antisymm (hs.irreducible.zConnected.subset_zIdentityComponent hs.subset h1)
  obtain ⟨u, hu, ⟨x, hxG, hxu⟩, h⟩ := hs.exists_open
  have : ZOpen (H.subgroupOf G : Set G) :=
    (hu.preimage (regular_subgroup_subtype G)).zOpen_subgroup ⟨⟨x, hxG⟩, hxu⟩
      (fun y hy => h ⟨y.prop, hy⟩)
  exact this.zIdentityComponent_le

theorem zIsComponent_zIdentityComponent (G : Subgroup X) :
    ZIsComponent (zIdentityComponent G : Set X) (G : Set X) := by
  obtain ⟨s, hs, h⟩ := zIrreducible_singleton.exists_component
    (singleton_subset_iff.mpr (show 1 ∈ (G : Set X) from G.one_mem))
  rwa [← hs.eq_zIdentityComponent (singleton_subset_iff.mp h)]

theorem zIrreducible_zIdentityComponent (G : Subgroup X) :
    ZIrreducible (zIdentityComponent G : Set X) :=
  (zIsComponent_zIdentityComponent G).irreducible

theorem ZConnected.zIrreducible_subgroup (hG : ZConnected (G : Set X)) :
    ZIrreducible (G : Set X) := by
  rw [← hG.zIdentityComponent_eq]
  exact zIrreducible_zIdentityComponent G

theorem ZConnected.zIrreducible_univ (h : ZConnected (univ : Set X)) :
    ZIrreducible (univ : Set X) :=
  ZConnected.zIrreducible_subgroup (G := ⊤) h

theorem zIrreducible_subgroup_iff :
    ZIrreducible (G : Set X) ↔ ZConnected (G : Set X) :=
  ⟨ZIrreducible.zConnected, ZConnected.zIrreducible_subgroup⟩

theorem zOpen_zIdentityComponent_top :
    ZOpen (zIdentityComponent (⊤ : Subgroup X) : Set X) := by
  obtain ⟨u, hu, hn, h⟩ := (zIsComponent_zIdentityComponent (⊤ : Subgroup X)).exists_open
  rw [Subgroup.coe_top, univ_inter] at hn h
  exact hu.zOpen_subgroup hn h

theorem zOpen_zIdentityComponent (G : Subgroup X) :
    ZOpen ((zIdentityComponent G).subgroupOf G : Set G) := by
  rw [← zIdentityComponent_top]
  exact zOpen_zIdentityComponent_top

theorem zIdentityComponent_relIndex_ne_zero (G : Subgroup X) :
    (zIdentityComponent G).relIndex G ≠ 0 :=
  Subgroup.finiteIndex_iff.mp (zOpen_zIdentityComponent G).finiteIndex

theorem zOpen_subgroupOf_iff :
    ZOpen (G.subgroupOf H : Set H) ↔ zIdentityComponent H ≤ G :=
  ⟨ZOpen.zIdentityComponent_le,
    fun h => (zOpen_zIdentityComponent H).subgroup_mono (Subgroup.comap_mono h)⟩

theorem ZClosed.relIndex_ne_zero_iff (hG : ZClosed (G : Set X)) :
    G.relIndex H ≠ 0 ↔ Groups.zIdentityComponent H ≤ G :=
  ⟨hG.zIdentityComponent_le,
    fun h => Subgroup.finiteIndex_iff.mp (zOpen_subgroupOf_iff.mpr h).finiteIndex⟩

end

section

variable [RegularMul X] [RegularInv X]

open scoped Pointwise

omit [RegularInv X] in
theorem ZConnected.subset_smul_zIdentityComponent (hs : ZConnected s) (h : s ⊆ G)
    {x : X} (hx : x ∈ s) :
    s ⊆ x • (zIdentityComponent G : Set X) := by
  have h' := (hs.image ((regular_const (y := x⁻¹)).mul regular_id')).subset_zIdentityComponent
    (G := G) (image_subset_iff.mpr (fun _ hy => G.mul_mem (G.inv_mem (h hx)) (h hy)))
    ⟨x, hx, inv_mul_cancel x⟩
  exact fun y hy => ⟨_, h' (mem_image_of_mem _ hy), mul_inv_cancel_left x y⟩

theorem smul_zIdentityComponent_eq {x : X} (hx : x ∈ G) :
    x • (zIdentityComponent G : Set X) = connectedComponentIn (G : Set X) x := by
  have hc : ZConnected (connectedComponentIn (G : Set X) x) :=
    ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  apply Subset.antisymm _
    (hc.subset_smul_zIdentityComponent (connectedComponentIn_subset ..) (mem_connectedComponentIn hx))
  exact ((zConnected_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')).2.subset_connectedComponentIn
    ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩
    (image_subset_iff.mpr (fun _ hy => G.mul_mem hx (zIdentityComponent_le G hy)))

variable [ZFiniteType X]

theorem zIsComponent_smul_zIdentityComponent {x : X} (hx : x ∈ G) :
    ZIsComponent (x • (zIdentityComponent G : Set X)) (G : Set X) where
  irreducible := (zIrreducible_zIdentityComponent G).image ((regular_const (y := x)).mul regular_id')
  subset := by rw [smul_zIdentityComponent_eq hx]; exact connectedComponentIn_subset ..
  maximal _ hu hus h := hu.zConnected.subset_smul_zIdentityComponent hus
    (h ⟨1, (zIdentityComponent G).one_mem, mul_one x⟩)

theorem ZIsComponent.eq_smul_zIdentityComponent (hs : ZIsComponent s (G : Set X))
    {x : X} (hx : x ∈ s) :
    s = x • (zIdentityComponent G : Set X) :=
  let ht := zIsComponent_smul_zIdentityComponent (hs.subset hx)
  hs.eq ht.irreducible ht.subset
    (hs.irreducible.zConnected.subset_smul_zIdentityComponent hs.subset hx)

end

/-! ## Centralizer and center -/

section

omit [Preaffine X]

/-- Center of a subgroup, as a subgroup of the ambient group. -/
def subgroupCenter (G : Subgroup X) : Subgroup X :=
  G ⊓ Subgroup.centralizer (G : Set X)

theorem subgroupCenter_le (G : Subgroup X) : subgroupCenter G ≤ G :=
  inf_le_left

theorem subgroupCenter_le_centralizer (G : Subgroup X) :
    subgroupCenter G ≤ Subgroup.centralizer (G : Set X) :=
  inf_le_right

theorem mem_subgroupCenter {x : X} :
    x ∈ subgroupCenter G ↔ x ∈ G ∧ ∀ g ∈ G, g * x = x * g :=
  .rfl

@[simp] theorem subgroupCenter_subgroupOf (G : Subgroup X) :
    (subgroupCenter G).subgroupOf G = Subgroup.center G := by
  ext x
  rw [Subgroup.mem_center_iff, Subgroup.mem_subgroupOf, mem_subgroupCenter]
  exact ⟨fun h y => Subtype.ext (h.2 y y.prop),
    fun h => ⟨x.prop, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩⟩

theorem map_subtype_center (G : Subgroup X) :
    (Subgroup.center G).map G.subtype = subgroupCenter G := by
  rw [← subgroupCenter_subgroupOf, Subgroup.map_subgroupOf_eq_of_le (subgroupCenter_le G)]

theorem le_normalizer_subgroupCenter (G : Subgroup X) :
    G ≤ Subgroup.normalizer (subgroupCenter G : Set X) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (subgroupCenter_le G),
    subgroupCenter_subgroupOf]
  infer_instance

end

section

variable [RegularMul X] [ZSeparated X]

theorem zClosed_centralizer (s : Set X) :
    ZClosed (Subgroup.centralizer s : Set X) :=
  zClosed_setOf_forall (p := fun x y => y ∈ s → y * x = x * y)
    fun _ => zClosed_setOf_forall fun _ =>
      (regular_const.mul regular_id').zClosed_eq (regular_id'.mul regular_const)

theorem ZClosed.subgroupCenter (hG : ZClosed (G : Set X)) :
    ZClosed (subgroupCenter G : Set X) :=
  hG.inf (zClosed_centralizer _)

@[simp] theorem centralizer_zClosure (s : Set X) :
    Subgroup.centralizer (zClosure s) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le subset_zClosure)
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx ⊢
  exact fun _ hy =>
    (regular_id'.mul regular_const).eqOn_zClosure (regular_const.mul regular_id')
      (fun _ hz => hx _ hz) hy

@[simp] theorem centralizer_zSubgroupClosure (s : Set X) :
    Subgroup.centralizer (zSubgroupClosure s : Set X) = Subgroup.centralizer s := by
  apply le_antisymm (Subgroup.centralizer_le (subset_zSubgroupClosure s))
  rw [Subgroup.le_centralizer_iff, zSubgroupClosure_le_iff (zClosed_centralizer _)]
  exact fun _ hx _ hy => (hy _ hx).symm

end

/-! ## Normalizers -/

@[fun_prop] theorem regular_mulAut_conj [RegularMul X] (x : X) :
    Regular (MulAut.conj x) :=
  (regular_const.mul regular_id').mul regular_const

section

variable [RegularMul X] [RegularInv X]

theorem ZClosed.normalizer (hs : ZClosed s) :
    ZClosed (Subgroup.normalizer s : Set X) := by
  let t := {x : X | ∀ y ∈ s, x * y * x⁻¹ ∈ s}
  have ht : ZClosed t := zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
    hs.preimage ((regular_id'.mul regular_const).mul regular_inv)
  have e : (Subgroup.normalizer s : Set X) = t ∩ (fun x => x⁻¹) ⁻¹' t := by
    ext x
    constructor
    · intro hx
      exact ⟨fun y hy => (hx y).mp hy, fun y hy => ((Subgroup.normalizer s).inv_mem hx y).mp hy⟩
    · exact fun hx y => ⟨hx.1 y, fun hy => by simpa [mul_assoc] using hx.2 _ hy⟩
  rw [e]
  exact ht.inter (ht.preimage regular_inv)

theorem normalizer_le_normalizer_zIdentityComponent (G : Subgroup X) :
    Subgroup.normalizer (G : Set X) ≤ Subgroup.normalizer (zIdentityComponent G : Set X) := by
  rw [Subgroup.le_normalizer_iff]
  intro x hx y hy
  have h := (regular_mulAut_conj x).mulEquiv_toMonoidHom.map_zIdentityComponent_le G
  rw [Subgroup.mem_normalizer_iff_map_conj_eq.mp hx] at h
  exact h ⟨y, hy, rfl⟩

theorem le_normalizer_zIdentityComponent (G : Subgroup X) :
    G ≤ Subgroup.normalizer (zIdentityComponent G : Set X) :=
  Subgroup.le_normalizer.trans (normalizer_le_normalizer_zIdentityComponent G)

instance normal_zIdentityComponent_subgroupOf (G : Subgroup X) :
    ((zIdentityComponent G).subgroupOf G).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (zIdentityComponent_le G)).mpr
    (le_normalizer_zIdentityComponent G)

omit [RegularInv X] in
theorem normalizer_le_normalizer_zSubgroupClosure (s : Set X) :
    Subgroup.normalizer s ≤ Subgroup.normalizer (zSubgroupClosure s : Set X) :=
  Subgroup.le_normalizer_iff.mpr fun x hx _ hy =>
    (regular_mulAut_conj x).mulEquiv_toMonoidHom.mapsTo_zSubgroupClosure
      (fun _ hz => (hx _).mp hz) hy

theorem zSubgroupClosure_le_normalizer {t : Set X} (h : s ⊆ Subgroup.normalizer t) :
    zSubgroupClosure s ≤ Subgroup.normalizer (zSubgroupClosure t : Set X) :=
  zSubgroupClosure_minimal (h.trans (normalizer_le_normalizer_zSubgroupClosure t))
    (zClosed_zSubgroupClosure t).normalizer

end

/-! ## Density and finite index -/

section

variable [RegularMul X] [RegularInv X] [ZFiniteType X]

theorem zIdentityComponent_of_dense (h : G ≤ H) (hd : (H : Set X) ⊆ zClosure (G : Set X)) :
    zIdentityComponent G = zIdentityComponent H ⊓ G ∧
      (zIdentityComponent H : Set X) ⊆ zClosure (zIdentityComponent G : Set X) := by
  obtain ⟨u, hu, he⟩ := zInducing_subtype_val.zOpen_iff.mp (zOpen_zIdentityComponent H)
  have e (x : X) (hx : x ∈ H) : x ∈ u ↔ x ∈ zIdentityComponent H :=
    Set.ext_iff.mp he ⟨x, hx⟩
  have hd' : (zIdentityComponent H : Set X) ⊆ zClosure ((zIdentityComponent H ⊓ G : Subgroup X) : Set X) := by
    intro x hx
    have hx' := zIdentityComponent_le H hx
    exact zClosure_mono (t := ((zIdentityComponent H ⊓ G : Subgroup X) : Set X))
      (fun y (hy : y ∈ u ∩ (G : Set X)) => ⟨(e y (h hy.2)).mp hy.1, hy.2⟩)
      (hu.inter_zClosure ⟨(e x hx').mpr hx, hd hx'⟩)
  have he' : zIdentityComponent G = zIdentityComponent H ⊓ G := by
    refine le_antisymm (le_inf (zIdentityComponent_mono h) (zIdentityComponent_le G))
      (ZConnected.le_zIdentityComponent (ZIrreducible.zConnected ?_) inf_le_right)
    rw [← zIrreducible_zClosure_iff,
      Subset.antisymm (zClosure_mono (fun _ hx => hx.1)) (zClosure_minimal hd' zClosed_zClosure)]
    exact (zIrreducible_zIdentityComponent H).zClosure
  exact ⟨he', he'.symm ▸ hd'⟩

theorem zIdentityComponent_zSubgroupClosure (G : Subgroup X) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) = zSubgroupClosure (zIdentityComponent G : Set X) :=
  le_antisymm
    ((zIdentityComponent_of_dense (subset_zSubgroupClosure _) (subset_of_eq (coe_zSubgroupClosure G))).2.trans
      (zClosure_subset_zSubgroupClosure _))
    (zSubgroupClosure_minimal (zIdentityComponent_mono (subset_zSubgroupClosure _))
      (zClosed_zSubgroupClosure _).zIdentityComponent)

theorem zIdentityComponent_zSubgroupClosure_mono (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (H : Set X)) ≤
      zIdentityComponent (zSubgroupClosure (G : Set X)) := by
  apply (zConnected_zIdentityComponent _).le_zIdentityComponent
  rw [zIdentityComponent_zSubgroupClosure]
  apply (zSubgroupClosure_le_iff (zClosed_zSubgroupClosure _)).mpr
  exact (zClosed_zSubgroupClosure _).zIdentityComponent_le
    (ne_zero_of_dvd_ne_zero hf (Subgroup.relIndex_dvd_of_le_left H (subset_zSubgroupClosure _)))

theorem zIdentityComponent_zSubgroupClosure_eq (h : G ≤ H) (hf : G.relIndex H ≠ 0) :
    zIdentityComponent (zSubgroupClosure (G : Set X)) =
      zIdentityComponent (zSubgroupClosure (H : Set X)) :=
  le_antisymm (zIdentityComponent_mono (zSubgroupClosure_mono h))
    (zIdentityComponent_zSubgroupClosure_mono hf)

end

end OAI.NumberTheory.Transcendence.Groups
