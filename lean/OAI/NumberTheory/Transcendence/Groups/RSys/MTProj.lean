module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Proj
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-!
# MT groups: connectedness and projections

* Connectedness of the MT group (using divisibility of the
  torus; one can also use regularity).
* Projections for identity components and MT groups.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

lemma MHS.zConnected_mt (M : MHS n) : ZConnected (M.mt : Set (GL n ℂ)) := by
  apply zConnected_iff_le_zIdentityComponent.mpr
  apply M.mt_minimal M.zClosed_mt.zIdentityComponent M.definedOver_mt.zIdentityComponent
  intro t
  let H := (zIdentityComponent M.mt).subgroupOf M.mt
  have hi : H.index ≠ 0 := zIdentityComponent_relIndex_ne_zero M.mt
  have root (x : ℂˣ) : ∃ z : ℂˣ, z ^ H.index = x := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x.val (Nat.pos_of_ne_zero hi)
    have : z ≠ 0 := by
      intro h
      rw [h, zero_pow hi] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z this, Units.ext (by simpa)⟩
  have : ∃ s : HT, s ^ H.index = t := by
    obtain ⟨a, ha⟩ := root t.1
    obtain ⟨b, hb⟩ := root t.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  obtain ⟨s, rfl⟩ := this
  rw [map_pow]
  exact H.pow_index_mem ⟨M.action s, M.action_mem_mt s⟩

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {X : RSys K I n} {Y : RSys K I m} {h : HT → I}

lemma IsMHS.zConnected_mt (hX : X.IsMHS h) :
    ZConnected (X.mt h : Set (GL n ℂ)) := by
  obtain ⟨M, hM⟩ := hX
  rw [hM.mt_eq]
  exact M.zConnected_mt

lemma IsMHS.mt_le_zIdentityComponent (hX : X.IsMHS h) :
    X.mt h ≤ zIdentityComponent X.group :=
  hX.zConnected_mt.le_zIdentityComponent (X.mt_le_group h)

namespace GeneratedBy

variable (p : X.GeneratedBy Y)

lemma range_rep : p.rep.range = X.group := by
  rw [rep, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr p.surjective_proj,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

lemma map_zIdentityComponent :
    ((zIdentityComponent Y.group).subgroupOf Y.group).map p.rep =
      zIdentityComponent X.group := by
  rw [p.regular_rep.map_zIdentityComponent_range Y.zClosed_group, p.range_rep]

lemma rep_mem_zIdentityComponent (g : Y.group) (hg : g.val ∈ zIdentityComponent Y.group) :
    p.rep g ∈ zIdentityComponent X.group :=
  p.map_zIdentityComponent.le ⟨g, hg, rfl⟩

lemma map_restrict_group {L : IntermediateField ℚ ℂ} {J : Type*}
    (hKL : K ≤ L) (r : J → I) :
    ((Y.restrict L r).group.subgroupOf Y.group).map p.rep = (X.restrict L r).group := by
  let q := p.restrict hKL r
  let i := Subgroup.inclusion (Y.group_restrict_le hKL r)
  have : q.rep = p.rep.comp i := MonoidHom.ext (p.proj_restrict hKL r)
  rw [← q.range_rep, this, MonoidHom.range_comp, Subgroup.inclusion_range]

lemma map_mt (h : HT → I) :
    ((Y.mt h).subgroupOf Y.group).map p.rep = X.mt h :=
  p.map_restrict_group le_top h

include p in
lemma mt_eq_of (hY : Y.mt h = zIdentityComponent Y.group) :
    X.mt h = zIdentityComponent X.group := by
  rw [← p.map_mt, hY, p.map_zIdentityComponent]

include p in
lemma group_eq_mt_of (hY : Y.group = Y.mt h) :
    X.group = X.mt h := by
  rw [← p.map_mt, ← hY, Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map, p.range_rep]

end GeneratedBy
end RSys
end OAI.NumberTheory.Transcendence.Groups
