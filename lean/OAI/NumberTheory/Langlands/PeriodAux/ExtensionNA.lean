module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# A nonarchimedean functional extension lemma

We formulate the bound as a family of constraints (not necessarily a norm).
Used to test continuity in de Rham periods.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.PeriodAux

open Metric

variable {k : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
    {V : Type} [AddCommGroup V] [Module k V]
    (Q : V → ℝ → Prop)
    (h0 : Q 0 0)
    (hs : ∀ c : k, ∀ x r, Q x r → Q (c • x) (‖c‖ * r))
    (hd : ∀ x r y s, Q x r → Q y s → Q (x - y) (max r s))

private def Bound (S : Submodule k (V × k)) : Prop :=
  ∀ z ∈ S, ∀ r, Q z.1 r → ‖z.2‖ ≤ r

include hd in
private theorem point {S : Submodule k (V × k)} (hS : Bound Q S) (x : V) :
    ∃ a : k, ∀ z ∈ S, ∀ r, Q (x - z.1) r → ‖a - z.2‖ ≤ r := by
  let I := {i : (V × k) × ℝ // i.1 ∈ S ∧ Q (x - i.1.1) i.2}
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨0, fun z hz r hr => (h.false ⟨(z, r), hz, hr⟩).elim⟩
  let T (i : I) := closedBall i.val.1.2 i.val.2
  have ht (i j : I) :
      dist i.val.1.2 j.val.1.2 ≤ max j.val.2 i.val.2 := by
    have hh := hd _ _ _ _ j.prop.2 i.prop.2
    rw [sub_sub_sub_cancel_left] at hh
    rw [dist_eq_norm]
    exact hS _ (S.sub_mem i.prop.1 j.prop.1) _ hh
  have hn i : (T i).Nonempty := by
    have := ht i i
    rw [max_self] at this
    exact ⟨_, this⟩
  have hle (i j : I) (hle : i.val.2 ≤ j.val.2) : T i ⊆ T j := by
    have := ht i j
    rw [max_eq_left hle] at this
    intro a ha
    exact (dist_triangle_max a _ _).trans
      (max_le ((mem_closedBall.mp ha).trans hle) this)
  have hdir : Directed (· ⊇ ·) T := by
    intro i j
    rcases le_total i.val.2 j.val.2 with e | e
    · exact ⟨i, Set.Subset.rfl, hle i j e⟩
    · exact ⟨j, hle j i e, Set.Subset.rfl⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hdir hn (fun _ => isCompact_closedBall _ _) (fun _ => isClosed_closedBall)
  exact ⟨a, fun z hz r hr => by
    rw [← dist_eq_norm]
    exact Set.mem_iInter.mp ha (⟨(z, r), hz, hr⟩ : I)⟩

include hd hs

private theorem enlarge {S : Submodule k (V × k)} (hS : Bound Q S) (x : V) :
    ∃ T : Submodule k (V × k), Bound Q T ∧ S ≤ T ∧ ∃ a, (x, a) ∈ T := by
  obtain ⟨a, ha⟩ := point Q hd hS x
  refine ⟨(k ∙ (x, a)) ⊔ S, ?_, le_sup_right, a,
    Submodule.mem_sup_left (T := S) (Submodule.mem_span_singleton_self (R := k) (x, a))⟩
  intro w hw
  obtain ⟨w', hw', z, hz, rfl⟩ :=
    (Submodule.mem_sup (p := k ∙ (x, a)) (p' := S)).mp hw
  obtain ⟨c, rfl⟩ :=
    (Submodule.mem_span_singleton (R := k) (y := (x, a))).mp hw'
  by_cases hc : c = 0
  · rw [hc, zero_smul, zero_add]
    exact hS z hz
  intro r hr
  change Q (c • x + z.1) r at hr
  change ‖c * a + z.2‖ ≤ r
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (inv_ne_zero hc))
  rw [← norm_mul, mul_add, inv_mul_cancel_left₀ hc]
  have h := hs c⁻¹ _ _ hr
  rw [smul_add, inv_smul_smul₀ hc] at h
  simpa [smul_eq_mul] using ha _ (S.neg_mem (S.smul_mem c⁻¹ hz))
    (‖c⁻¹‖ * r) (by simpa using h)

private theorem extend {S : Submodule k (V × k)} (hS : Bound Q S) :
    ∃ T : Submodule k (V × k), Bound Q T ∧ S ≤ T ∧ ∀ x, ∃ a, (x, a) ∈ T := by
  have hm : ∃ T, S ≤ T ∧ Maximal (Bound Q) T := by
    refine zorn_le_nonempty₀ {T | Bound Q T} ?_ S hS
    intro c hc hh y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    refine ⟨⨆ z : c, z.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z, hz⟩⟩
    intro w hw
    obtain ⟨z, hz⟩ := (Submodule.mem_iSup_of_directed _ (hh.directed (f := id))).mp hw
    exact (show Bound Q z.val from hc z.prop) w hz
  obtain ⟨T, hST, hT, hmax⟩ := hm
  refine ⟨T, hT, hST, fun x => ?_⟩
  obtain ⟨U, hU, hTU, a, ha⟩ := enlarge Q hs hd hT x
  exact ⟨a, hmax hU hTU ha⟩

include h0

/-- Existential nonarchimedean Hahn–Banach with abstract bounds.
One-point normalization. -/
public theorem exists_test (v : V) (hv : ∀ (a : k) r, Q (a • v) r → ‖a‖ ≤ r) :
    ∃ L : V →ₗ[k] k, L v = 1 ∧ ∀ x r, Q x r → ‖L x‖ ≤ r := by
  let S := k ∙ (v, (1 : k))
  have hS : Bound Q S := by
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    change ∀ r, Q (a • v) r → ‖a * 1‖ ≤ r
    rw [mul_one]
    exact hv a
  obtain ⟨T, hT, hST, h⟩ := extend Q hs hd hS
  choose f hf using h
  have eq x (a : k) (ha : (x, a) ∈ T) : f x = a := by
    have := hT _ (T.sub_mem (hf x) ha) 0 (by simpa using h0)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  let L : V →ₗ[k] k :=
    { toFun := f
      map_add' := fun x y => eq _ _ (T.add_mem (hf x) (hf y))
      map_smul' := fun c x => eq _ _ (T.smul_mem c (hf x)) }
  exact ⟨L, eq v _ (hST (Submodule.mem_span_singleton_self _)),
    fun x => hT _ (hf x)⟩

end OAI.NumberTheory.Langlands.PeriodAux
