module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Contract
public import OAI.NumberTheory.RankCircuits.XL.Auto.Normalize

/-!
# Local density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable (q : Primes)

lemma exists_pos_rat {x : ℚ_[q]} {U : Set ℚ_[q]} (h : U ∈ 𝓝 x) :
    ∃ r : ℚ, 0 < r ∧ (r : ℚ_[q]) ∈ U := by
  obtain ⟨n,hn⟩ := exists_pow_bounded _ Padic.norm_p_lt_one x
  have hp : (q.val : ℚ_[q]) ≠ 0 := by exact_mod_cast q.property.ne_zero
  let y : ℤ_[q] := ⟨_,hn⟩
  let f (z : ℤ_[q]) := ((z : ℚ_[q]) + 1) / (q.val : ℚ_[q]) ^ n
  have c : Continuous f :=
    (PadicInt.isOpenEmbedding_coe.continuous.add continuous_const).div_const _
  have e : f (y - 1) = x := by
    dsimp only [f]
    rw [PadicInt.coe_sub, PadicInt.coe_one, sub_add_cancel]
    change ((q.val : ℚ_[q]) ^ n * x) / (q.val : ℚ_[q]) ^ n = x
    field_simp
  have m : f ⁻¹' U ∈ 𝓝 (y - 1) := c.continuousAt (e.symm ▸ h)
  obtain ⟨_,hu,a,rfl⟩ := mem_closure_iff_nhds.mp (PadicInt.denseRange_natCast _) _ m
  refine ⟨(a+1) / (q.val : ℚ) ^ n,
    div_pos (by positivity) (pow_pos (by exact_mod_cast q.property.pos) _), ?_⟩
  simpa [f] using hu

lemma dense_pos_unit :
    DenseRange (fun r : {r : ℚˣ // 0 < (r : ℚ)} => fieldUnit q r.val) := by
  intro x
  rw [Units.isEmbedding_val₀.closure_eq_preimage_closure_image, Set.mem_preimage,
    mem_closure_iff_nhds]
  intro U h
  obtain ⟨r,hr,e⟩ := exists_pos_rat q h
  exact ⟨_, e, _, ⟨⟨Units.mk0 r hr.ne',hr⟩,rfl⟩,rfl⟩

lemma dense_qrat : DenseRange (qrat q) := by
  let H := (qrat q).range.topologicalClosure
  have m (g : QG) : qrat q g ∈ H :=
    (qrat q).range.le_topologicalClosure ⟨g,rfl⟩
  have c : IsClosed (H : Set (Gq q)) := Subgroup.isClosed_topologicalClosure _
  have t : GL2.turn ∈ H := by simpa using m QG.turn
  have u (x : ℚ_[q]) : GL2.upper x ∈ H := by
    refine (Padic.denseRange_ratCast _).induction_on x ?_ ?_
    · exact c.preimage GL2.continuous_upper
    · intro r
      simpa using m (QG.upper r)
  have d (x : ℚ_[q]ˣ) : GL2.diagA x ∈ H := by
    refine (dense_pos_unit q).induction_on x ?_ ?_
    · exact c.preimage GL2.continuous_diagA
    · rintro ⟨r,hr⟩
      simpa [fieldUnit] using m (QG.diagA _ hr)
  exact fun x => GL2.mem_of_diagA x H u (GL2.lower_mem_of_upper H t u) (d _)

end OAI.NumberTheory.RankCircuits.XL.Auto
