module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLFunctions
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTrace

/-!
# Trace and counts

On the definite tower the count is just the normalized coset trace
on the functions representation.

This file also gives a lemma on compatibility of
partition identities, for comparisons known at deeper level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.JL

open Function

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type} [MulAction G X] {K J : Subgroup G} {g : G}

namespace B

lemma avg_fiber (hk : K.IsCO) (hj : J.IsCO) (hn : Neat X K)
    (e : J ≤ K) (v : (B G X ℂ).Fixed J)
    (a : Orb X K) [Fintype {b : Orb X J // Orb.drop e b = a}] :
    (∑ b : {b : Orb X J // Orb.drop e b = a}, fixedEquiv hj.isOpen v b.1)
      = J.relIndex K * fixedEquiv hk.isOpen ((B G X ℂ).avgFixed K v) a := by
  obtain ⟨x, rfl⟩ := Orb.mk_surjective a
  let := finite_rcosets K hk hj
  let := Fintype.ofFinite (K ⧸ J.subgroupOf K)
  have smooth : (B G X ℂ).IsSmooth := action_invariant
  rw [← Equiv.sum_comp (Orb.slots hn e x), fixedEquiv_mk, ← eval_apply,
    Rep.coe_avgFixed, smooth.avg_eq_cosets hk.isCompact v.2,
    map_smul, map_sum, smul_eq_mul, mul_inv_cancel_left₀ (ridx_ne hj hk)]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [← c.out_eq]
  rfl

lemma coset_fiber (hk : K.IsCO) (hj : J.IsCO) (hn : Neat X K)
    (hc : Corr J g K) (v : (B G X ℂ).Fixed K)
    (a : Orb X K) [Fintype {b : Orb X J // Orb.drop hc.1 b = a}] :
    (∑ b : {b : Orb X J // Orb.drop hc.1 b = a}, fixedEquiv hk.isOpen v (Orb.shift hc.2 b.1))
      = J.relIndex K * fixedEquiv hk.isOpen ((B G X ℂ).cosetEnd g K v) a := by
  let vg : (B G X ℂ).Fixed J := ⟨_, (B G X ℂ).Fixed_anti (le_levelAt.mpr hc.2)
    (translate_fixed _ v.2 g)⟩
  change _ = _ * fixedEquiv hk.isOpen ((B G X ℂ).avgFixed K vg) a
  rw [← avg_fiber hk hj hn hc.1 vg a]
  apply Finset.sum_congr rfl
  rintro ⟨b, h⟩ _
  obtain ⟨x, rfl⟩ := Orb.mk_surjective b; rfl

private lemma trace_pi {A : Type} [Fintype A] [DecidableEq A]
    (t : Module.End ℂ (A → ℂ)) :
    LinearMap.trace ℂ _ t = ∑ a : A, t (Pi.single a 1) a := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ..)]
  simp [Matrix.trace, LinearMap.toMatrix'_apply]

lemma cosetTrace_count [Finite (Orb X K)] [Finite (Orb X J)]
    (hk : K.IsCO) (hj : J.IsCO) (hn : Neat X K) (hc : Corr J g K) :
    (B G X ℂ).cosetTrace g K = count X g K := by
  classical
  let := Fintype.ofFinite (Orb X K)
  let := Fintype.ofFinite (Orb X J)
  rw [count_eq hk hj hn hc, eq_div_iff (ridx_ne hj hk), mul_comm]
  let e : _ ≃ₗ[ℂ] (Orb X K → ℂ) := fixedEquiv hk.isOpen
  rw [Rep.cosetTrace_def, ← LinearMap.trace_conj' _ e, trace_pi, Finset.mul_sum]
  change _ = (Nat.card {a : Orb X J // Fixed a g K} : ℂ)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole,
    ← Fintype.sum_fiberwise (Orb.drop hc.1)]
  apply Finset.sum_congr rfl
  intro a _
  rw [LinearEquiv.conj_apply_apply]
  rw [← coset_fiber hk hj hn hc (e.symm _) a]
  apply Finset.sum_congr rfl
  intro b _
  rw [show fixedEquiv hk.isOpen = e from rfl, e.apply_symm_apply]
  simp [Pi.single_apply, fixed_iff hc, b.property]

end B

lemma UnifLat.cosetTrace_count {Γ : Subgroup G} (h : UnifLat Γ)
    (hk : K.IsCO) (hn : Neat (Z Γ) K) (g : G) :
    (B G (Z Γ) ℂ).cosetTrace g K = count (Z Γ) g K :=
  haveI := h.finite_orb hk.isOpen
  haveI := h.finite_orb (src_co hk g).isOpen
  B.cosetTrace_count hk (src_co hk g) hn (le_srcLevel.mp le_rfl)

/-- Fixed point finiteness, descendable to refinements by the partition. -/
def FiniteFix (X : Type) [MulAction G X] (g : G) (K : Subgroup G) : Prop :=
  ∃ T : Subgroup G, Corr T g K ∧ Finite (Fix X T g K)

/-- Refinement for comparing count and coset-trace differences. -/
lemma count_compare_shrink {π : Rep.{0} ℂ G} (ha : π.IsAdm) (c : ℂ)
    (hk : K.IsCO) (hj : J.IsCO) (e : J ≤ K) (hn : Neat X K) {g g' : G}
    (fin : FiniteFix X g K) (fin' : FiniteFix X g' K)
    (h : ∀ k ∈ K,
      count X (g * k) J - count X (g'*k) J =
        c * (π.cosetTrace (g * k) J - π.cosetTrace (g'*k) J)) :
    count X g K - count X g' K =
      c * (π.cosetTrace g K - π.cosetTrace g' K) := by
  obtain ⟨_, hc, hf⟩ := fin
  obtain ⟨_, hc', hf'⟩ := fin'
  have := finite_rcosets K hk hj
  let := Fintype.ofFinite (K ⧸ J.subgroupOf K)

  let s (i : K ⧸ J.subgroupOf K) := i.out
  have reps (i) : ↑(s i) = i := i.out_eq
  rw [count_partition hk hj hn hc hf e s reps,
    count_partition hk hj hn hc' hf' e s reps, ← sub_div,
    div_eq_iff (ridx_ne hj hk), ← Finset.sum_sub_distrib]
  simp_rw [fun i => h _ (s i).property]
  have t := ha.cosetTrace_partition hk hj e s (by simp_rw [reps]; exact bijective_id)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, t, t,
    show J.relIndex K = Fintype.card _ from Nat.card_eq_fintype_card]
  rw [← mul_sub, mul_assoc, mul_comm _ (_ - _)]

end OAI.NumberTheory.Transcendence.Modularity.JL
