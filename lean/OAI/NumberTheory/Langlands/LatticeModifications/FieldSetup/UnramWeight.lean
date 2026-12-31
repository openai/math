module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Plaques.WeightFixed
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic

/-!
# Donor-independent weights at the unit level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Plaques Set

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

structure UnramSmall (s : Set (AutoSpace S.n F)) : Prop extends
    RegularSet (markMeasure S.n F) s where
  compact : IsCompact (closure s)
  level (g) : g ∈ S.b → (g⁻¹ • ·) ⁻¹' s = s

def unramWeights : Submodule ℂ (BFun (AutoSpace S.n F)) :=
  (Submodule.span ℂ (ind '' {s | S.UnramSmall s})).topologicalClosure

namespace Scope

open Topology.Langlands

variable {S} {p q : Nat.Primes} (l : S.Scope p) (k : S.Scope q)

abbrev unitK : Subgroup l.J := J.unit _ _ _ _

abbrev weightsUnram : Submodule ℂ l.Weight :=
  letI := l.action; l.labels.weightsFixed l.unitK

abbrev smallUnram (s : Set (AutoSpace S.n F)) :=
  letI := l.action; s ∈ l.labels.small ∧ Fixed l.unitK s

lemma mem_weightsUnram (x : l.Weight) :
    x ∈ l.weightsUnram ↔ ∀ j ∈ l.unitK, l.weightRep j x = x :=
  letI := l.action; l.labels.mem_weightsFixed _

variable [HaveLocale]

lemma unitK_co : IsCO l.unitK := J.Valid.co ..


lemma level_factor {g} (h : g ∈ S.b) :
    ∃ j ∈ l.unitK, ∃ v : awayK S.n F p S.b, g = insertPrime (l.localize j) * v.val := by
  obtain ⟨j,hj⟩ := l.localize_homeo.surjective (primePart p g)
  have u : j ∈ l.unitK := (l.localize_mem _).mp (by
    rw [hj]
    exact l.b_good.max h)
  refine ⟨j,u, ⟨_,⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (l.insert_mem _ u)) h, ?_⟩⟩,
    (mul_inv_cancel_left ..).symm⟩
  change primePart p ((insertPrime (l.localize j))⁻¹ * g) = 1
  rw [map_mul,map_inv,primePart_insertPrime,hj, inv_mul_cancel]

lemma smallUnram_iff (s) : l.smallUnram s ↔ S.UnramSmall s := by
  let := l.action
  constructor
  · rintro ⟨hs,f⟩
    have sm := (l.geometry_OK.matches.small s).mp hs
    refine ⟨sm.toRegularSet,sm.compact,fun g hg => ?_⟩
    obtain ⟨j,hj,v,rfl⟩ := l.level_factor hg
    have b : (v.val⁻¹ • ·) ⁻¹' s = s := sm.invariant v
    simp only [mul_inv_rev, mul_smul]
    rw [← preimage_preimage,b]
    exact f j hj
  · intro h
    have f : Fixed l.unitK s := fun j hj => h.level _ (l.insert_mem _ hj)
    refine ⟨(l.geometry_OK.matches.small s).mpr ?_,f⟩
    exact ⟨⟨h.toRegularSet, fun (v : awayK S.n F p S.b) => h.level _ v.prop.1,
      Filter.mem_of_superset l.unitK_co.mem_nhds f⟩,h.compact⟩

lemma unram_small_iff (s) : l.smallUnram s ↔ k.smallUnram s := by
  rw [l.smallUnram_iff,k.smallUnram_iff]

private lemma unram_ambient :
    letI := l.action
    l.weightsUnram.map l.labels.weights.subtype = S.unramWeights := by
  let := l.action
  rw [weightsUnram, l.labels.fixed_in_ambient _ l.unitK_co.isCompact l.unitK_co.mem_nhds]
  change (Submodule.span ℂ (ind '' {s | l.smallUnram s})).topologicalClosure = _
  simp only [l.smallUnram_iff]
  rfl

lemma unram_iff (x) :
    x ∈ S.unramWeights ↔
      ∃ hx : (letI := l.action; x ∈ l.labels.weights), (⟨x,hx⟩ : l.Weight) ∈ l.weightsUnram := by
  let := l.action
  rw [← l.unram_ambient]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.prop,hy⟩, by rintro ⟨_,h⟩; exact ⟨_,h,rfl⟩⟩

lemma of_unram (x : l.Weight) (h : x ∈ l.weightsUnram) : x.val ∈ S.unramWeights :=
  (l.unram_iff _).mpr ⟨x.prop,h⟩

def localWeight (x : S.unramWeights) : l.weightsUnram :=
  have h := (l.unram_iff _).mp x.prop
  ⟨⟨_, h.choose⟩,h.choose_spec⟩

def globalWeight (x : l.weightsUnram) : S.unramWeights :=
  ⟨_, l.of_unram _ x.prop⟩


lemma localWeight_val (x : S.unramWeights) :
    (l.localWeight x).val.val = x.val := rfl

lemma globalWeight_val (x : l.weightsUnram) :
    (l.globalWeight x).val = x.val.val := rfl

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
