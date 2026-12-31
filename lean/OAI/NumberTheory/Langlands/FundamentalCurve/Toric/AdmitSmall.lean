module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCallCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Replica
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DeviceCalls
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Route

/-!
# Small admitted outputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
open BS Link
open scoped BigOperators

omit [NeutralTensor R] in
private lemma d_mid {F G H K : BS A} {v : ℝ}
    (h : F.d H ^ 2 ≤ v) (k : G.d K ^ 2 ≤ v) :
    (F.mid G).d (H.mid K) ^ 2 ≤ v := by
  have q : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
  suffices (F.mid G).d (H.mid K) ^ 2 ≤ (1/2) * (F.d H ^ 2 + G.d K ^ 2) by linarith
  refine (d_area ..).le (((d_area ..).add (d_area ..)).mul _) fun t => ?_
  unfold mid
  linarith [F.call_mix G H K q t, H.call_mix K F G q t]

private lemma d_widen (N : BS B) (F : BS (B ⊗ᵣ A)) (C : Reg R) :
    (F.widen C).d (((0 : BS C) ⊗ₛ N) ⊗ₛ (0 : BS A)) = F.d (N ⊗ₛ (0 : BS A)) := by
  rw [widen, ← mv_unassoc, d_mv, d_tensR]

private def Shadow (p : Bank R rel) (S : Cell rel A) (v : ℝ)
    {B : Reg R} (N : BS B) : Prop :=
  ∃ F : BS (B ⊗ᵣ A), Admit p S F ∧ F.d (N ⊗ₛ (0 : BS A)) ^ 2 ≤ v

private lemma shadow_double {N : BS B} {v : ℝ} (h : Shadow p S v N) :
    Shadow p S v N.replica := by
  obtain ⟨F,a,b⟩ := h
  refine ⟨_, ((a.widen B).move (braid ..)).mid (a.widen B), ?_⟩
  rw [replica, ← mid_self (0 : BS A), ← tensor_mid]
  apply d_mid
  · rw [← mv_braid (0 : BS B) N, ← mv_after, d_mv, d_widen]
    exact b
  · rw [d_widen]
    exact b

variable [Fintype ι] [Nonempty ι]

private lemma shadow_exists (p : Bank R rel)
    (s : S.Legal) {v : ℝ} (h : ∀ i, (S.x i).sq ≤ v) :
    ∃ B, ∃ N : BS B, N.mean = 0 ∧ Shadow p S v N := by
  obtain ⟨d,ok⟩ := p.supply S.lo S.hi s.pos s.le
  let Y : Fleet rel (1 : Reg R) := 0
  refine ⟨_, d.put Y, ?_, d.emit S 1 Y, ?_, ?_⟩
  · simp [Y, d.put_mean]
  · exact Admit.seed ok zero_lt_one Fleet.box_zero (by simp) (by simp)
  · rw [Device.emit, Fleet.scale_one, inv_one, BS.scale_one]
    have e := (d.widen Y A).symm
    rw [BS.mv_eq] at e
    rw [e, d_mv]
    refine (d.d_sq _ _).trans (Finset.expect_le Finset.univ_nonempty (fun i _ => ?_))
    rw [Fleet.tensor_apply, Fleet.tensor_apply, d_tensR, Fleet.zero_apply, d_zero_sq]
    exact h i

lemma small_admit (p : Bank R rel)
    (s : S.Legal) {v : ℝ} (v0 : 0 ≤ v) (h : ∀ i, (S.x i).sq ≤ v) (ε : ℝ) (e : 0 < ε) :
    ∃ (B : Reg R) (F : BS (B ⊗ᵣ A)), Admit p S F ∧ F.sq ≤ v + ε := by
  obtain ⟨_,_,m,z⟩ := shadow_exists p s h
  have pos : 0 < √(v+ε) - √v :=
    sub_pos.mpr (Real.sqrt_lt_sqrt v0 (by linarith))
  obtain ⟨B, N, ⟨F, a, b⟩, u⟩ := BS.exists_small
    (fun _ => Shadow p S v) m z shadow_double pos
  refine ⟨_,_,a,?_⟩
  have t := F.triangle (N ⊗ₛ (0 : BS A)) ((0 : BS B) ⊗ₛ (0 : BS A))
  rw [d_tensL, tensor_zero_zero] at t
  rw [← d_zero_sq]
  exact (Real.le_sqrt (d_nonneg ..) (by linarith)).mp
    (by linarith [(Real.le_sqrt (d_nonneg ..) v0).mpr b])

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
