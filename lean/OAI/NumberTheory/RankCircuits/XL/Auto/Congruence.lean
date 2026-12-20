module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Principal

/-!
# Congruence neighborhoods; density of naturals in profinite integers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


private lemma exists_res_mem_aux {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {x : X} {U : Set X} (h : U ∈ 𝓝 x)
    (P : (N : ℕ) → [NeZero N] → X → Prop)
    (c : ∀ (N : ℕ) [NeZero N], IsClosed {y | P N y})
    (anti : ∀ {N M : ℕ} [NeZero N] [NeZero M], M ∣ N → ∀ y, P N y → P M y)
    (ext : ∀ y, (∀ (N : ℕ) [NeZero N], P N y) → y = x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, P N y → y ∈ U := by
  have (n : ℕ+) : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  obtain ⟨n,hn⟩ := Level.directed_contains (U := U)
    (fun n : ℕ+ => {y | P n y}) (fun _ => c _) (fun n m =>
      ⟨n*m, fun {y} => anti (N := (n*m : ℕ+)) (dvd_mul_right n.val m.val) y,
        fun {y} => anti (N := (n*m : ℕ+)) (dvd_mul_left m.val n.val) y⟩)
    (fun y hy => by
      have e := ext y (fun N i => hy ⟨N,Nat.pos_of_ne_zero i.out⟩)
      rwa [e])
  exact ⟨n,inferInstance,fun _ hy => hn hy⟩

namespace ZHat

lemma exists_res_mem {x : ZHat} {U : Set ZHat} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end ZHat

namespace UnitHat

lemma exists_res_mem {x : UnitHat} {U : Set UnitHat} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end UnitHat

namespace KA

lemma exists_res_mem {x : KA} {U : Set KA} (h : U ∈ 𝓝 x) :
    ∃ (N : ℕ) (_ : NeZero N), ∀ y, res N y = res N x → y ∈ U := by
  apply exists_res_mem_aux h
  · exact fun N _ => isClosed_eq (continuous_res N) continuous_const
  · intro N M _ _ d y e
    rw [← cast_res d, ← cast_res d, e]
  · exact fun _ => ext_res

end KA

lemma exists_large_nat_mem {x : ZHat} {U : Set ZHat} (h : U ∈ 𝓝 x) (B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ (n : ZHat) ∈ U := by
  obtain ⟨N,i,H⟩ := ZHat.exists_res_mem h
  refine ⟨(ZHat.res N x).val + B*N,
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero i.out)) (Nat.le_add_left ..),
    H _ ?_⟩
  simp

lemma ZHat.dense_nat : DenseRange (fun n : ℕ => (n : ZHat)) := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U h
  obtain ⟨n,_,hn⟩ := exists_large_nat_mem h 0
  exact ⟨_,hn,n,rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
