module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Powers
public import OAI.NumberTheory.Langlands.QuatStr.Rotor
import OAI.NumberTheory.Langlands.QuatStr.Rank
import OAI.NumberTheory.Langlands.HeckeLFunctions.Coords

/-!
# Recover the algebra of left quaternions

Paper 3 §23, `ring:forms` opening. Orthogonality and commutant as in
the manuscript, slightly simplified: only test two-term differences
in kernel; use as intermediate class all bounded operators passing
that orthogonality test (not requiring even a finite rank condition).
We still get all projected rank-one operators as tests for commutation;
they realize all quaternion line comparisons needed to identify left action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace QuatStr

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

section
variable [InnerProductSpace ℝ E] {D : Type*} (cross : E → E → D)

/-- `T` pairs to zero against differences in kernel. The formula works as-is
when `T` isn't itself Hilbert–Schmidt. Only requires metric up to scale
(by cancellation). -/
def Test (T : E →L[ℝ] E) : Prop :=
  ∀ x y z w, cross x y = cross z w → ⟪T x, y⟫_ℝ = ⟪T z, w⟫_ℝ

/-- Intrinsic predicate cutting out the algebra of left quaternions. -/
def Left (A : E →L[ℝ] E) : Prop :=
  ∀ T, Test cross T → ∀ x, A (T x) = T (A x)
end

attribute [local instance] InnerProductSpace.complexToReal
variable [InnerProductSpace ℂ E] (Q : QuatStr E)

private def arrow (x y : E) := Q.proj (rankOne ℝ y x)

private lemma exchange (x y z w : E) :
    ⟪Q.arrow x y z, w⟫_ℝ = ⟪Q.arrow z w x, y⟫_ℝ := by
  simp only [arrow, proj_rankOne_sum, smul_apply, sum_apply, rankOne_apply,
    real_inner_smul_left, sum_inner]
  refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
  rw [← (Q.act q).inner_map_map (Q.act q x) z, ← (Q.act q).inner_map_map (Q.act q y) w,
    ← real_inner_comm (Q.act q z) x, ← real_inner_comm (Q.act q w) y]
  have e : q.mul q = .one := by cases q <;> rfl
  rcases Q.act_mul q q with h | h <;> rw [h, h, e, act_one, act_one]
  rw [inner_neg_left, inner_neg_left, neg_mul_neg]

private theorem criterion {D : Type*} (cross : E → E → D)
    (h : ∀ x y z w, cross x y = cross z w ↔ Q.arrow x y = Q.arrow z w)
    (A : E →L[ℝ] E) :
    Left cross A ↔ ∃ q, A = Q.op q := by
  constructor
  · intro hA
    cases subsingleton_or_nontrivial E
    · exact ⟨0, ContinuousLinearMap.ext fun _ => Subsingleton.elim ..⟩
    obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
    let c q := ⟪Q.act q x, A x⟫_ℝ
    refine ⟨⟨c .one, c .i, c .j, c .k⟩, ?_⟩
    ext y
    have ht : Test cross (Q.arrow x y) :=
      fun z w v u e => by rw [Q.exchange, (h ..).mp e, Q.exchange]
    have comm := hA _ ht x
    have he : Q.arrow x y x = (4 : ℝ)⁻¹ • y := by
      rw [arrow, proj_rankOne_complex, inner_self_eq_norm_sq_to_K, hx,
        show ⟪Q.J x, x⟫_ℂ = 0 from Q.omega_self x]
      simp
    rw [he, map_smul, arrow, proj_rankOne_sum, smul_apply, sum_apply, Q4.sum] at comm
    rw [op_apply]
    exact smul_right_injective _ (by norm_num : (4 : ℝ)⁻¹ ≠ 0) comm
  · rintro ⟨q, rfl⟩ T ht x
    have ht' : Q.Commutes T := by
      intro r x
      apply ext_inner_right ℝ
      intro y
      obtain ⟨z, rfl⟩ := (Q.act r).surjective y
      rw [LinearIsometryEquiv.inner_map_map]
      exact ht _ _ _ _ ((h ..).mpr (Q.proj_rankOne_act ..))
    unfold Commutes at ht'
    simp only [Q.op_apply, map_add, map_smul, ← Q.act_i, ← Q.act_j, ht']

end QuatStr

namespace HeckeLFunctions.Album.Powers

open Analysis.Langlands

open FundamentalCurve Sites Forms CompactlySupported
open scoped PTensor
attribute [local instance] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
  {A : Album k G H} {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} (p : A.Powers d₀)
  (P : Permission G.Z) (i : PairIdx P.n)

/-- Recovery using the real Hilbert product and reduced connecting map
(even just two-term comparisons on rank-one cross inputs). Applies in
particular to any permission on the square. -/
theorem recognition (B : H →L[ℝ] H) :
    QuatStr.Left
      (fun x y : H => (p.sound P).good.boundary
        (PSquare.mul ℝ (Legs.single ℝ i.i x) (Legs.single ℝ i.j y), 0)) B ↔
      ∃ q, B = H.quat.op q := by
  refine QuatStr.criterion _ _ (fun x y z w => ?_) B
  have he : Function.Injective (Weight.edge (E := H) i) := by
    intro a b h
    have := congrArg (·.2 i) h
    simpa [Weight.edge_snd] using this
  refine (p.sound P).coeff.eq_iff.symm.trans ?_
  rw [(p.sound P).incl, (p.sound P).incl,
    ← sub_eq_zero, ← map_sub, Prod.mk_sub_mk, sub_self,
    (p.sound P).zero_iff, map_zero, map_sub, sub_eq_zero, ← Tens.pair_tmul, ← Tens.pair_tmul,
    wtT_pair, wtT_pair, crossProj_tmul, crossProj_tmul, he.eq_iff]
  rfl

end HeckeLFunctions.Album.Powers

end OAI.NumberTheory.Langlands
