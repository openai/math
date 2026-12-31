module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.FrameRank
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngleProof.Scale
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Real-place angular rigidity
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.LocalLaw.AngleProof
open scoped RealInnerProductSpace
open LieAlg

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Module

section

variable (H : LieSubalgebra ℝ (LieAlg G))

local notation "P" => (H.toSubmodule)ᗮ

private lemma invariant {x y : LieAlg G} (hx : x ∈ H) (hy : y ∈ P) : ⁅x,y⁆ ∈ P := by
  intro z hz
  rw [← inner_lie]
  exact hy _ (H.lie_mem hz hx)

private def centralizing : LieIdeal ℝ (LieAlg G) where
  carrier := {x | x ∈ H ∧ ∀ y ∈ P, ⁅x,y⁆ = 0}
  zero_mem' := ⟨H.zero_mem, by simp⟩
  add_mem' {x z} hx hz := ⟨H.add_mem hx.1 hz.1,
    fun y hy => by rw [add_lie, hx.2 y hy, hz.2 y hy, add_zero]⟩
  smul_mem' r x hx := ⟨H.smul_mem r hx.1,
    fun y hy => by rw [smul_lie, hx.2 y hy, smul_zero]⟩
  lie_mem := by
    intro z x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp
      (show z ∈ H.toSubmodule ⊔ P by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
    rw [add_lie, ← lie_skew b x, hx.2 b hb, neg_zero, add_zero]
    refine ⟨H.lie_mem ha hx.1, fun y hy => ?_⟩
    rw [lie_lie, hx.2 y hy, hx.2 _ (invariant H ha hy), lie_zero, sub_self]


private theorem dim_simple [LieAlgebra.IsSimple ℝ (LieAlg G)]
    (hd : finrank ℝ H + 2 = finrank ℝ (LieAlg G)) :
    finrank ℝ (LieAlg G) ≤ 3 := by
  have hdim : finrank ℝ P = 2 :=
    Nat.add_left_cancel (H.toSubmodule.finrank_add_finrank_orthogonal.trans hd.symm)
  have hb : centralizing H = ⊥ := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (centralizing H) with h|h
    · exact h
    have ht : H.toSubmodule = ⊤ := by
      apply top_unique
      intro x _
      have hx : x ∈ centralizing H := by rw [h]; trivial
      exact hx.1
    change finrank ℝ H.toSubmodule + 2 = _ at hd
    rw [ht, finrank_top] at hd
    omega
  let e := (stdOrthonormalBasis ℝ P).reindex (finCongr hdim)
  let out (i : Fin 2) := (e i).1
  let f : H →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪x.1, ⁅out 0, out 1⁆⟫
      map_add' := fun x y => inner_add_left x.1 y.1 _
      map_smul' := fun r x => real_inner_smul_left x.1 _ _ }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change ⟪x.1, ⁅out 0, out 1⁆⟫ = 0 at hx
    have z (i j : Fin 2) : ⟪out i, ⁅x.1,out j⁆⟫ = 0 := by
      rw [real_inner_comm, inner_lie]
      fin_cases j <;> fin_cases i
      · simp
      · exact hx
      · rw [← lie_skew, inner_neg_right, neg_eq_zero]; exact hx
      · simp

    have zero (i : Fin 2) : ⁅x.1,out i⁆ = 0 := by
      let u : P := ⟨_,invariant H x.2 (e i).2⟩
      have eu j : ⟪e j,u⟫ = 0 := z j i
      have hu := e.sum_repr' u
      simp only [eu, zero_smul, Finset.sum_const_zero] at hu
      exact congrArg Subtype.val hu.symm
    have hz : x.1 ∈ centralizing H := by
      refine ⟨x.2, fun y hy => ?_⟩
      let u : P := ⟨y,hy⟩
      have h := e.sum_repr' u
      rw [Fin.sum_univ_two] at h
      have h' : ⟪e 0,u⟫ • out 0 + ⟪e 1,u⟫ • out 1 = y := congrArg Subtype.val h
      rw [← h', lie_add, lie_smul, lie_smul, zero, zero, smul_zero, smul_zero, add_zero]
    rw [hb] at hz
    exact Subtype.ext hz
  have := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_self] at this
  omega

end

private lemma orbit (q : SU2 →ₜ* G) (hq : Function.Surjective (LieAlg.map q))
    {x : LieAlg G} (hx : x ≠ 0) (y : LieAlg G) :
    ∃ (a : G) (t : ℝ), y = t • Ad a x := by
  let e := LieAlg.map q (SU2.axis SU2.i)
  have aux (z : LieAlg G) : ∃ (a : G) (t : ℝ), t • Ad a e = z := by
    obtain ⟨w,rfl⟩ := hq z
    obtain ⟨a,ha⟩ := SU2.exists_Ad_axis_i w
    rw [← ha, map_smul, map_Ad]
    exact ⟨_,_,rfl⟩
  obtain ⟨a,t,rfl⟩ := aux x
  obtain ⟨b,s,rfl⟩ := aux y
  have ht : t ≠ 0 := by rintro rfl; exact hx (zero_smul ..)
  refine ⟨b * a⁻¹,s / t,?_⟩
  rw [map_smul, smul_smul, div_mul_cancel₀ _ ht, ← Ad_mul, inv_mul_cancel_right]

private lemma full_frame {J : LieAlg G →ₗ[ℝ] (V →L[ℝ] V)}
    (hd : finrank ℝ (LieAlg G) ≤ 3) (h : Angular J) (hne : J ≠ 0)
    {κ : Type} [Fintype κ] (F : Frame J κ)
    (q : SU2 →ₜ* G) (hq : F.Integrates q) :
    Function.Surjective (LieAlg.map q) := by
  rw [finrank_eq_card_basis F.b.toBasis, Fintype.card_sum, Fintype.card_fin] at hd
  let : IsEmpty κ := Fintype.card_eq_zero_iff.mp (by omega)
  intro y
  change y ∈ (LieAlg.map q).toLinearMap.range
  rw [← F.b.sum_repr' y]
  apply Submodule.sum_mem
  rintro (i|j) _
  · apply Submodule.smul_mem
    refine ⟨(2 / F.c)⁻¹ • SU2.axis (SU2.tri i), ?_⟩
    change LieAlg.map q _ = _
    rw [map_smul, hq, inv_smul_smul₀ (div_ne_zero (by norm_num) (F.c_ne h hne))]
  · exact isEmptyElim j

end AngleProof
open AngleProof

theorem angularReal : AngularReal := by
  intro G V _ _ _ _ _ _ _ _ _ J h hcod horbit
  obtain ⟨H,hH⟩ := hcod
  obtain ⟨x,t,hx,ht,e⟩ := horbit
  have hd := dim_simple H hH
  have hn : J ≠ 0 := by
    rintro rfl
    have := e 1
    simp [ht.ne'] at this
  obtain ⟨F⟩ := exists_frame h hn (J.finrank_range_le.trans hd)
  obtain ⟨q,hq⟩ := F.integrates h hn
  have hm := full_frame hd h hn F q hq
  have hc : Clifford J := by
    intro y
    obtain ⟨a,s,rfl⟩ := orbit q hm hx y
    refine ⟨s * s * -t, ?_⟩
    rw [map_smul, smul_mul_assoc, mul_smul_comm, e, smul_smul, smul_smul]
  have hs : Function.Surjective q :=
    Set.range_eq_univ.mp (IsClopen.eq_univ
      ⟨(isCompact_range q.continuous).isClosed, (LieAlg.isOpen_range_iff q).mpr hm⟩
      (Set.range_nonempty _))
  exact ⟨⟨q,hs⟩, F.exponent h hn hc q hq hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
