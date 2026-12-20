module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Principal

/-!
# Truncating finite adeles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma Level.Good.eventually_mem {L : Level} (h : L.Good) (g : GA) :
    ∀ᶠ q in cofinite, evG q g ∈ (L q).map (kin q) := by
  filter_upwards [g.eventually_integral, h.eventually_top] with q hg he
  rw [he, ← MonoidHom.range_eq_map]
  exact hg

namespace GA

open scoped Classical in
/-- Keep specified components; replace others with 1. -/
def keep (S : Set Primes) : GA →* GA where
  toFun g := GA.of (fun q => if q ∈ S then evG q g else 1) (by
    filter_upwards [g.eventually_integral] with q h
    split
    · exact h
    · exact Subgroup.one_mem _)
  map_one' := GA.ext (by simp)
  map_mul' _ _ := GA.ext (by
    intro q
    simp only [evG_of, map_mul]
    split <;> simp)

variable {q : Primes} {S : Set Primes}

@[simp] lemma evG_keep_mem (h : q ∈ S) (g : GA) :
    evG q (keep S g) = evG q g := by simp [keep,h]

@[simp] lemma evG_keep_notMem (h : q ∉ S) (g : GA) :
    evG q (keep S g) = 1 := by simp [keep,h]


@[simp] lemma keep_empty (g : GA) : keep ∅ g = 1 :=
  GA.ext (by simp)

lemma keep_insert (h : q ∉ S) (g : GA) :
    keep (insert q S) g = hereG q (evG q g) * keep S g := by
  apply GA.ext
  intro l
  rcases eq_or_ne l q with rfl|n
  · simp [h]
  by_cases t : l ∈ S <;> simp [n,t]

lemma tendsto_keep (g : GA) :
    Tendsto (fun s : Finset Primes => keep s g) atTop (𝓝 g) := by
  have : Tendsto (fun s : Finset Primes => (keep s g)⁻¹ * g) atTop (𝓝 1) := by
    apply Level.full_basis_ga.tendsto_right_iff.mpr
    intro N _
    let B q := ((Level.full N) q).map (kin q)
    have e : {q | evG q g ∉ B q}.Finite := (Level.good_full N).eventually_mem g
    filter_upwards [eventually_ge_atTop e.toFinset] with s hs
    apply (Level.mem_ga_iff ..).mpr
    intro q
    by_cases h : q ∈ (s : Set Primes)
    · rw [map_mul, map_inv, evG_keep_mem h, inv_mul_cancel]
      exact Subgroup.one_mem _
    rw [map_mul, map_inv, evG_keep_notMem h, inv_one, one_mul]
    by_contra hn
    exact h (hs (e.mem_toFinset.mpr hn))
  simpa using this.inv.const_mul g

lemma mem_of_components {U : Subgroup GA} (c : IsClosed (U : Set GA))
    {g : GA} (h : ∀ q, hereG q (evG q g) ∈ U) :
    g ∈ U := by
  refine c.mem_of_tendsto (tendsto_keep g) (Eventually.of_forall fun s => ?_)
  change keep _ g ∈ U
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s n ih =>
    rw [Finset.coe_insert, keep_insert (by simpa)]
    exact U.mul_mem (h q) ih

lemma keep_mem_ga {L : Level} {g : GA} (h : g ∈ L.ga) (S : Set Primes) :
    keep S g ∈ L.ga := by
  rw [Level.mem_ga_iff] at *
  intro q
  by_cases u : q ∈ S
  · rw [evG_keep_mem u]
    exact h q
  · rw [evG_keep_notMem u]
    exact Subgroup.one_mem _

lemma continuous_keep (S : Set Primes) : Continuous (keep S) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  apply Level.full_basis_ga.tendsto_right_iff.mpr
  intro N hN
  exact (Level.full_basis_ga.eventually_iff).mpr
    ⟨N,hN,fun _ h => keep_mem_ga h S⟩

end GA

end OAI.NumberTheory.RankCircuits.XL.Auto
