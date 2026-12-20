module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Stack
public import OAI.NumberTheory.RankCircuits.XL.Pit.Water
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sound

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

namespace Crew
open Rotor Wash

variable {E : Face p} {R : Rotor E} {ι : Type} (S : Crew R ι)

def coord : R.Slot → ι → QL p :=
  Sum.elim S.x (Sum.elim (fun i => S.y i) (fun i => S.w i))

lemma pull_coord {ι' : Type} (u : ι' → ι) :
    (fun i => S.coord i ∘ u) = (S.pull u).coord := by
  funext i
  rcases i with (_ | (_ | _)) <;> rfl

lemma coord_red (i k) : Reduces (S.coord i k) 0 := by
  rcases i with (i | (i | i))
  · exact S.red_a _ k
  · have h := S.red_b (R.up i) k
    rw [not_ne_iff.mp i.property.2] at h
    exact h
  · exact S.red_c _ k

lemma coord_small (i k) : ‖S.coord i k‖ < 1 := reduces_zero.mp (S.coord_red i k)

lemma coord_pool (i) : S.coord i ∈ pool S.z := by
  rcases i with (i | (i | i))
  · exact S.pool_a _
  · exact S.pool_b _
  · exact S.pool_c _

lemma up_absent (h : ¬ E.NorthRow) : S.y 1 = 0 := by rw [y,R.up_short h,b_one]

lemma down_absent (h : ¬ E.SouthRow) : S.w 1 = 0 := by rw [w,R.down_short h,c_one]

variable [Finite ι]

lemma generation (P : Subalgebra ℤ_[p] (ι → QL p)) :
    EntriesIn P S.z ↔ ∀ i, S.coord i ∈ P := by
  refine ⟨fun h i => (pool_le.mpr h) (S.coord_pool i),fun h =>
    S.generate P (fun i => h (R.x i)) (fun i => ?_) (fun i => ?_)⟩
  · by_cases t : R.Ice i
    · rw [y,S.ice_b t]
      exact P.algebraMap_mem _
    by_cases n : i ≠ 1 ∨ E.NorthRow
    · exact h (R.y i ⟨n,t⟩)
    push Not at n
    rw [n.1,S.up_absent n.2]
    exact zero_mem _
  · by_cases n : i ≠ 1 ∨ E.SouthRow
    · exact h (R.w i n)
    push Not at n
    rw [n.1,S.down_absent n.2]
    exact zero_mem _

lemma deep_pool :
    R.weight.deep p S.coord 0 = (pool S.z).toSubmodule := by
  rw [Weight.deep_zero]
  congr 1
  rw [le_antisymm_iff, Algebra.adjoin_le_iff, Set.range_subset_iff, pool_le,
    S.generation]
  exact ⟨S.coord_pool,fun i => Algebra.subset_adjoin ⟨i,rfl⟩⟩

def I : Water p (ι → QL p) where
  atW := R.weight.deep p S.coord
  mono := Weight.deep_anti p R.weight S.coord
  mul := Weight.deep_mul
  one := Weight.one_mem_deep p R.weight S.coord
  pval := Weight.prime_mem_deep p R.weight S.coord le_rfl
  finite := by rw [S.deep_pool]; exact pool_fg _

lemma start {v} (h : v ∈ pool S.z) : v ∈ S.I 0 :=
  show v ∈ R.weight.deep p S.coord 0 from by rw [S.deep_pool]; exact h

lemma weight_x (i) : S.x i ∈ S.I (R.wx i) :=
  R.weight.var_mem_deep p S.coord (i := R.x i) le_rfl

lemma weight_w (i) : S.w i ∈ S.I (R.ww i) := by
  by_cases n : i ≠ 1 ∨ E.SouthRow
  · exact R.weight.var_mem_deep p S.coord (i := R.w i n) le_rfl
  push Not at n
  rw [n.1,S.down_absent n.2]
  exact zero_mem _

local notation "q" => algebraMap ℤ_[p] (ι → QL p)

lemma residue_rep {v} (h : v ∈ S.I 0) :
    ∃ c, v - q c ∈ S.I 1 ∧ ∀ k, Reduces (v k) (𝔯 p c) := by
  have eq : S.I 0 = (Algebra.adjoin ℤ_[p] (Set.range S.coord)).toSubmodule :=
    Weight.deep_zero p R.weight S.coord
  rw [eq,Subalgebra.mem_toSubmodule] at h
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    rcases h with ⟨i,rfl⟩
    refine ⟨0,?_,fun k => by rw [map_zero]; exact S.coord_red _ _⟩
    rw [map_zero,sub_zero]
    exact R.weight.var_mem_deep p S.coord (R.weight.pos i)
  | algebraMap c => exact ⟨c,by rw [sub_self]; exact zero_mem _,fun _ => ink_reduces _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,va,ra⟩ := hx
    obtain ⟨b,vb,rb⟩ := hy
    refine ⟨a+b,?_,fun k => by rw [map_add]; exact (ra k).add (rb k)⟩
    rw [map_add,add_sub_add_comm]
    exact add_mem va vb
  | mul x y _ my hx hy =>
    obtain ⟨a,va,ra⟩ := hx
    obtain ⟨b,vb,rb⟩ := hy
    refine ⟨a*b,?_,fun k => by rw [map_mul]; exact (ra k).mul (rb k)⟩
    rw [map_mul,← sub_add_sub_cancel _ (q a * y), ← sub_mul, ← mul_sub, ← Algebra.smul_def]
    exact add_mem (S.I.prod va (show y ∈ S.I 0 from by rw [eq]; exact my)) (S.I.sm _ vb)

lemma tiny {v} (h : v ∈ pool S.z) (r : ∀ k, Reduces (v k) 0) : v ∈ S.I 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ => rw [show v = 0 from funext isEmptyElim]; exact zero_mem _
  | inr hι =>
    obtain ⟨k⟩ := hι
    obtain ⟨a,va,ra⟩ := S.residue_rep (S.start h)
    have qa : q a ∈ S.I 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact S.I.redzero ((ra k).unique (r k)) S.I.one
    exact (sub_add_cancel v (q a)) ▸ add_mem va qa

end Crew
end OAI.NumberTheory.RankCircuits.XL.Pit
