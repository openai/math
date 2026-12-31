module

public import OAI.NumberTheory.Langlands.GM.Component
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Components of monodromy and Zariski density
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open LAG GM
variable (k : Type) [Field k] {A P : Type} [Group A] [Coord k A] [RegularGroup k A]
  [Group P] (f : P →* A)

abbrev components (G : Subgroup A) := G ⧸ (idComp k G).subgroupOf G

abbrev proj (G : Subgroup A) : G →* components k G := QuotientGroup.mk' _

abbrev envelope := zClosureGroup k f.range
abbrev lift : P →* envelope k f := zClosureRestrict k f

def pi : P →* components k (envelope k f) := (proj k _).comp (lift k f)

variable {G : Subgroup A} {k}

theorem proj_eq (x y : G) :
    proj k G x = proj k G y ↔ x.val⁻¹ * y.val ∈ idComp k G := QuotientGroup.eq

theorem proj_one (x : G) :
    proj k G x = 1 ↔ x.val ∈ idComp k G := QuotientGroup.eq_one_iff _

def cut (δ : components k G) :=
  ((Subgroup.zpowers δ).comap (proj k G)).map G.subtype

theorem cut_le (δ : components k G) : cut δ ≤ G := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem idComp_le_cut (δ : components k G) : idComp k G ≤ cut δ := by
  intro x hx
  exact ⟨⟨x,idComp_le hx⟩, by
    change proj k G ⟨x,_⟩ ∈ Subgroup.zpowers δ
    rw [(proj_one _).mpr hx]
    exact (Subgroup.zpowers δ).one_mem, rfl⟩

theorem cut_one : cut (1 : components k G) = idComp k G := by
  refine le_antisymm ?_ (idComp_le_cut _)
  rintro _ ⟨x,hx,rfl⟩
  exact (proj_one x).mp (by simpa using hx)

variable [Affine k A]

theorem closed_cut (δ : components k (envelope k f)) :
    ZClosed k (cut δ : Set A) :=
  zClosed_of_between zClosed_zClosureGroup (cut_le δ) (idComp_le_cut δ)

theorem pi_surj : Function.Surjective (pi k f) := by
  intro δ
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ δ
  obtain ⟨_,⟨g,rfl⟩,h⟩ := component_rep zClosed_zClosureGroup
    le_zClosureGroup (fun _ => id) x.property
  exact ⟨g, ((proj_eq x _).mpr h).symm⟩

variable [TopologicalSpace P]

theorem fibers_open [TopologicalSpace k] [T1Space k] [TopologicalSpace A]
    [CompatibleTopology k A]
    (h : Continuous f) (s) : IsOpen ((pi k f) ⁻¹' s) := by
  let t : Set A := Subtype.val '' ((proj k (envelope k f)) ⁻¹' sᶜ)
  have c : ZClosed k t := by
    apply zClosed_of_sat (G := envelope k f) zClosed_zClosureGroup
    · rintro _ ⟨x,_,rfl⟩
      exact x.property
    · rintro _ ⟨x,hx,rfl⟩ y hy
      refine ⟨x * ⟨y,idComp_le hy⟩, ?_, rfl⟩
      rw [Set.mem_preimage, map_mul, (proj_one (G := envelope k f) ⟨y,idComp_le hy⟩).mpr hy, mul_one]
      exact hx
  rw [← isClosed_compl_iff]
  have e : (pi k f ⁻¹' s)ᶜ = f ⁻¹' t := by
    ext g
    exact ⟨fun hx => ⟨lift k f g,hx,rfl⟩, by
      rintro ⟨x,hx,u⟩
      have z : x = lift k f g := Subtype.ext u
      subst x
      exact hx⟩
  rw [e]
  exact c.isClosed.preimage h

variable [CompactSpace P] [TotallyDisconnectedSpace P] [IsTopologicalGroup P]

omit [Affine k A] in
theorem component_cover {x : envelope k f} {U} (o : IsOpen U) {g} (hg : g ∈ U)
    (hx : proj k _ x = pi k f g) : x.val ∈ zClosure k (f '' U) := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.preimage (continuous_const (y := g) |>.mul continuous_id')) (by simpa)
  have q : (N.toSubgroup.map f).IsFiniteRelIndex f.range := by
    constructor
    rw [← Subgroup.index_comap]
    exact ne_zero_of_dvd_ne_zero (Subgroup.index_ne_zero_of_finite (H := N.toSubgroup))
      (Subgroup.index_dvd_of_le (Subgroup.le_comap_map ..))
  have z := idComp_zClosure_le_of_finiteIndex q ((proj_eq (lift k f g) x).mp hx.symm)
  rw [← mul_inv_cancel_left (lift k f g).val x.val]
  refine (regular_const.mul regular_id).mapsTo_zClosure
    (s := (N.toSubgroup.map f : Set A)) ?_ z
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨g*y,hN hy,map_mul f _ _⟩

variable {f} {δ : components k (envelope k f)} {Q : Type}
  [Group Q] [TopologicalSpace Q]
  {j : Q →* P} {r : Q →* cut δ}

omit [Affine k A] in
theorem cut_cover (ho : IsOpenMap j) (hr : ∀ a, (r a).val = f (j a))
    {U} (o : IsOpen U) {g} (hg : g ∈ U) (x : cut δ)
    (hx : proj k _ ⟨_,cut_le δ x.property⟩ = pi k f (j g)) :
    x ∈ zClosure k (r '' U) := by
  have z := component_cover f (ho U o) ⟨_,hg,rfl⟩ hx
  rw [zClosure_subtype]
  exact zClosure_mono (by rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨_, ⟨_,ha,rfl⟩,hr _⟩) z

omit [Affine k A] in
theorem cut_dense (ho : IsOpenMap j) (hr : ∀ a, (r a).val = f (j a))
    {g} (hg : Subgroup.zpowers (pi k f (j g)) = Subgroup.zpowers δ) :
    ZDense k (Set.range r) := by
  rw [← Set.image_univ, ZDense, Set.eq_univ_iff_forall]
  rintro ⟨_,x,hx,rfl⟩
  change proj k _ x ∈ Subgroup.zpowers δ at hx
  rw [← hg] at hx
  obtain ⟨m,hm⟩ := hx
  apply cut_cover ho hr isOpen_univ (Set.mem_univ (g ^ m))
  rw [map_zpow, map_zpow]
  exact hm.symm
