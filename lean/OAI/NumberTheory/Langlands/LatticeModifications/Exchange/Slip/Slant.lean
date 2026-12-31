module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-!
# Binary local comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip

open AlgebraicGeometry.Langlands

open Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}

omit [IsAlgClosed K] in
lemma locally_domains {ι : Type} [Finite ι]
    {P : (B : Slip K) → (A →ₐ[K] B) → Prop}
    (u : ι → Set (Berk A)) (reg : ∀ i, IsRegion K (u i)) (cov : ∀ x, ∃ i, x ∈ u i)
    (h : ∀ i (B : Slip K) (f : A →ₐ[K] B), IsDom (u i) f → P B f) :
    A.Locally P := by
  let I := {i | (u i).Nonempty}
  have nt (i : I) : Nontrivial (reg i).alg := by
    obtain ⟨x,hx⟩ := i.2
    obtain ⟨z,_⟩ := (reg i).isDom.surj hx
    exact ⟨0,1,fun e => by simpa using congrArg z e⟩
  exact ⟨⟨I, fun i => ⟨(reg i).alg⟩,
    fun i => (reg i).res, fun i => ⟨_,(reg i).isDom⟩, fun x => by
      obtain ⟨i,hi⟩ := cov x
      exact ⟨⟨i,x,hi⟩,(reg i).isDom.surj hi⟩⟩,fun i => h i _ _ (reg i).isDom⟩

omit [CompleteSpace K] [IsAlgClosed K] in
private lemma bounds {x y : K} (h : dist x y < 1) :
    (‖y‖ ≤ 1 → ‖x‖ ≤ 1) ∧ (1 ≤ ‖x‖ → 1 ≤ ‖y‖) := by
  have d : ‖x‖ ≤ max (dist x y) ‖y‖ := by simpa using dist_triangle_max x y 0
  exact ⟨fun k => d.trans (max_le h.le k), fun k =>
    (le_max_iff.mp (k.trans d)).resolve_left h.not_ge⟩

lemma reciprocal (r : Ban K A) (h : ∀ x, 1 ≤ ‖Ban.eval x r‖) :
    ∃ s : Ban K A, ‖s‖ ≤ 1 ∧ r*s = 1 := by
  have nz (x) : Ban.eval x r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (h x))
  have w : Ban.Approx (fun x => (Ban.eval x r)⁻¹) := by
    intro ε he
    obtain ⟨n,a,g,hg⟩ := Ban.approx r (min ε (1/2)) (by positivity)
    have ge (x) := (bounds ((hg x).2.trans_lt (lt_of_le_of_lt (min_le_right ..) (by norm_num)))).2 (h x)
    have ng (x) := norm_pos_iff.mp (zero_lt_one.trans_le (ge x))
    obtain ⟨u,rfl⟩ := (Affinoid.isUnit_iff K a).mpr fun x =>
      (hg x).1 ▸ pow_ne_zero _ (ng x)
    refine ⟨n,↑u⁻¹,fun x => (g x)⁻¹,fun x => ⟨?_,?_⟩⟩
    · rw [inv_pow,(hg x).1,map_units_inv]
    · rw [dist_inv_inv₀ (nz x) (ng x)]
      exact (div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le (h x) (ge x))).trans
        ((hg x).2.trans (min_le_left ..))
  obtain ⟨s,hs⟩ := Ban.exists_of_approx w
  refine ⟨s,(Ban.norm_le_iff zero_le_one).mpr (fun x => ?_),Ban.ext (fun x => ?_)⟩
  · rw [hs,norm_inv]
    exact inv_le_one_of_one_le₀ (h x)
  · rw [map_mul,hs,map_one,mul_inv_cancel₀ (nz x)]

lemma slant (r : Ban K A) : A.Locally fun B f =>
    ‖Ban.map f r‖ ≤ 1 ∨ ∃ s : Ban K B, ‖s‖ ≤ 1 ∧ Ban.map f r * s = 1 := by
  classical
  obtain ⟨n,a,g,hg⟩ := Ban.approx r (1/2) (by positivity)
  have hp : ringExpChar K ^ n ≠ 0 := pow_ne_zero n (expChar_pos K _).ne'
  apply locally_domains (fun b : Bool => if b then laurent {a} ∅ else laurent ∅ {a})
  · intro b; split <;> exact isRegion_laurent ..
  · intro x; simpa [laurent,or_comm] using le_total 1 (x a)
  intro b B f h
  have d (x) : dist (Ban.eval x r) (g x) < 1 := ((hg x).2.trans_lt (by norm_num))
  split at h
  · left
    apply (Ban.norm_le_iff zero_le_one).mpr
    intro x
    rw [Ban.eval_map]
    apply (bounds (d _)).1
    apply le_of_pow_le_pow_left₀ hp zero_le_one
    rw [← norm_pow,(hg _).1,one_pow]
    exact (h.mem (Berk.pt x)).1 a (by simp)
  · right
    apply reciprocal
    intro x
    rw [Ban.eval_map]
    apply (bounds ((dist_comm ..).trans_lt (d _))).2
    apply le_of_pow_le_pow_left₀ hp (norm_nonneg _)
    rw [← norm_pow,(hg _).1,one_pow]
    exact (h.mem (Berk.pt x)).2 a (by simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip
