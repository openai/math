module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Multilinear tables for epicenter mass

Use list notation as in vertical energy worksheets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

structure StencilForm (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  table : List V → ℝ
  vanish {ls} : ls.length ≠ n → table ls = 0
  perm {ls ls'} : ls.Perm ls' → table ls = table ls'
  add (x y ls) : table ((x+y)::ls) = table (x::ls) + table (y::ls)
  smul (s : ℝ) (x ls) : table ((s • x)::ls) = s * table (x::ls)

namespace StencilForm

variable {n : ℕ} {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  (F : StencilForm n V)

def comp (f : V' →ₗ[ℝ] V) : StencilForm n V' where
  table ls := F.table (ls.map f)
  vanish h := F.vanish (by rw [List.length_map]; exact h)
  perm h := F.perm (h.map _)
  add _ _ _ := by rw [List.map_cons,map_add,F.add]; rfl
  smul _ _ _ := by rw [List.map_cons,map_smul,F.smul]; rfl

/-- Top part of the exponential in divided-power normalization. -/
def vol (x : V) := F.table (List.replicate n x) / n.factorial

lemma vol_comp (f : V' →ₗ[ℝ] V) (x) : (F.comp f).vol x = F.vol (f x) := by
  simp [vol,comp]

lemma zero (ls) : F.table (0::ls) = 0 := by
  simpa using F.smul 0 0 ls

def consLinear (ls : List V) : V →ₗ[ℝ] ℝ where
  toFun x := F.table (x::ls)
  map_add' x y := F.add x y _
  map_smul' x y := F.smul x y _

lemma move (ls x ls') :
    F.table (ls ++ x::ls') = F.table (x::(ls ++ ls')) :=
  F.perm List.perm_middle

lemma perm_replicate (ls x ls') {m : ℕ} :
    F.table (ls ++ List.replicate m x ++ ls') =
    F.table (List.replicate m x ++ ls ++ ls') :=
  F.perm (List.perm_append_comm.append_right _)

lemma replicate_smul (m : ℕ) (s : ℝ) (x ls) :
    F.table (List.replicate m (s • x) ++ ls) =
    s ^ m * F.table (List.replicate m x ++ ls) := by
  induction m generalizing ls with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,F.smul,← F.move,
        ih,F.move,List.replicate_succ,pow_succ',mul_assoc]
    rfl

lemma vol_smul (s : ℝ) (x) : F.vol (s • x) = s ^ n * F.vol x := by
  unfold vol
  rw [← mul_div_assoc]
  simpa using congrArg (· / (n.factorial : ℝ)) (F.replicate_smul n s x [])

/-- Vanishing determined by generating inputs. -/
lemma table_eq_of_span (G : StencilForm n V) {S : Set V}
    (h : ∀ ls : List V, (∀ x ∈ ls, x ∈ S) → F.table ls = G.table ls)
    (ls : List V) (hl : ∀ x ∈ ls, x ∈ Submodule.span ℝ S) :
    F.table ls = G.table ls := by
  suffices ∀ ks : List V, (∀ x ∈ ks, x ∈ S) →
      F.table (ls ++ ks) = G.table (ls ++ ks) by
    simpa using this [] (by simp)
  induction ls with
  | nil => exact h
  | cons x ls ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at hl
    intro ks hk
    change F.table (x::_) = _
    refine Submodule.span_induction
      (p := fun x _ => F.table (x::(ls ++ ks)) = G.table (x::(ls ++ ks)))
      ?_ ?_ ?_ ?_ hl.1
    · intro y hy
      rw [← F.move,← G.move]
      exact ih hl.2 _ (by simpa [hy] using hk)
    · rw [F.zero,G.zero]
    · rintro _ _ _ _ h₁ h₂
      rw [F.add,G.add,h₁,h₂]
    · rintro _ _ _ h₁
      rw [F.smul,G.smul,h₁]

/-- Symmetric telescoping. -/
lemma replicate_sub (i : ℕ) (x y : V) (ls : List V) :
    F.table (List.replicate (i+1) x ++ ls) -
      F.table (List.replicate (i+1) y ++ ls) =
      ∑ j ∈ Finset.range (i+1), F.table ((x-y)::(
        List.replicate (i-j) y ++ List.replicate j x ++ ls)) := by
  let g := fun j => F.table (List.replicate (i+1-j) y ++ List.replicate j x ++ ls)
  trans g (i+1) - g 0
  · simp [g]
  · rw [← Finset.sum_range_sub]; refine Finset.sum_congr rfl fun j hj => ?_
    unfold g
    rw [Finset.mem_range] at hj
    rw [show i+1-(j+1) = i-j by omega, show i+1-j = (i-j)+1 by omega]
    simp only [List.replicate_succ,List.append_assoc,List.cons_append]
    rw [F.move]
    exact (map_sub (F.consLinear _) x y).symm


end StencilForm
namespace StencilForm

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (F : StencilForm n V)
  {X : Type*} [TopologicalSpace X]

lemma continuous_table (ls : List (X → V)) (h : ∀ f ∈ ls, Continuous f)
    (ks : List V) :
    Continuous fun x => F.table (ls.map (· x) ++ ks) := by
  let b := Module.finBasis ℝ V
  induction ls generalizing ks with
  | nil => simp [continuous_const]
  | cons f ls ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    let g (i) (x : X) := F.table (ls.map (· x) ++ b i :: ks)
    have aux : Continuous fun x => ∑ i, b.coord i (f x) * g i x :=
      continuous_finsetSum _ fun i _ =>
        ((b.coord i).continuous_of_finiteDimensional.comp h.1).mul (ih h.2 _)
    refine aux.congr fun x => ?_
    simp only [g,List.map_cons,List.cons_append,F.move]
    let T := F.consLinear (ls.map (· x) ++ ks)
    change ∑ i, b.coord i (f x) • T (b i) = T (f x)
    simp_rw [← map_smul, ← map_sum]
    exact congrArg T (b.sum_repr (f x))

lemma continuous_vol : Continuous F.vol := by
  have h := F.continuous_table (List.replicate n (@id V))
    (fun _ hf => (List.mem_replicate.mp hf).2 ▸ continuous_id) []
  simp only [List.map_replicate,id_eq,List.append_nil] at h
  exact h.div_const _


open Filter Topology

lemma hasDerivAt_replicate (i : ℕ) (ls : List V) (x y : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.table (List.replicate (i+1) (x + s • y) ++ ls))
      (((i+1:ℕ):ℝ) * F.table (List.replicate i (x + t • y) ++ y::ls)) t := by
  let z (s : ℝ) := x + s • y
  let g (j : ℕ) (s : ℝ) :=
    F.table (y::(List.replicate (i-j) (z t) ++ List.replicate j (z s) ++ ls))
  have hg (j) : Continuous (g j) := by
    have hz : Continuous z := by unfold z; fun_prop
    have h := F.continuous_table
      ((fun _ => y)::(List.replicate (i-j) (fun _ => z t) ++ List.replicate j z))
      (by
        simp only [List.mem_cons,List.mem_append,List.mem_replicate]
        rintro _ (rfl|⟨_,rfl⟩|⟨_,rfl⟩)
        · exact continuous_const
        · exact continuous_const
        · exact hz) ls
    simpa only [List.map_cons,List.map_append,List.map_replicate,List.cons_append,g] using h
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Continuous fun s => ∑ j ∈ Finset.range (i+1), g j s :=
    continuous_finsetSum _ fun j _ => hg _
  have hr : ∑ j ∈ Finset.range (i+1), g j t =
      ((i+1:ℕ):ℝ) * F.table (List.replicate i (x+t • y) ++ y::ls) := by
    rw [F.move, ← nsmul_eq_mul, ← Finset.card_range (i+1), ← Finset.sum_const,
      Finset.card_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    unfold g
    rw [← List.replicate_add, Nat.sub_add_cancel (by omega)]
  rw [← hr]
  refine (h.continuousWithinAt (x:=t) (s:={t}ᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ t at hs
  rw [slope_def_field,eq_div_iff (sub_ne_zero.mpr hs)]
  rw [replicate_sub,add_sub_add_left_eq_sub, ← sub_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => (mul_comm ..).trans (F.smul ..).symm

lemma hasDerivAt_divided (i : ℕ) (ls : List V) (x y : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
      F.table (List.replicate (i+1) (x + s • y) ++ ls) / (i+1).factorial)
      (F.table (List.replicate i (x + t • y) ++ y::ls) / i.factorial) t := by
  convert (F.hasDerivAt_replicate i ls x y t).div_const ((i+1).factorial : ℝ) using 1; try rfl
  rw [Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left]
  exact_mod_cast Nat.succ_ne_zero i

end StencilForm
end OAI.NumberTheory.Langlands.LatticeModifications
