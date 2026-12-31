module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Compensation

/-!
# Spooled steps

Allocating k·k! copies (or a fixed multiple) of plain increments
with width (1/k!)·θ for a fixed rational vector. To reuse with any
coarser gear, allow a free k ≤ √lane.n. All statements pointwise
with explicit `Lane.single` syntax as well as in-filter readiness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter
namespace Lane

/-- A drawer can spool q copies of a width x. -/
structure CanSpool (l : Lane) (F : Face) (x : Col → ℚ) (q : ℕ) : Prop where
  supp : F.supports x
  nonneg : 0 ≤ x
  aligned (c) : Aligned l.n (x c)
  le (c) : q * x c ≤ l.n

def stretch (x : Col → ℚ) (k : ℚ) : Col → ℚ := k • x

/-- The ith copy, suitable for with-cardinality allocations. -/
def single (l : Lane) (b j : ℕ) (x : Col → ℚ) (i : ℕ) : Tokens :=
  l.bar b j (stretch x i) (stretch x ((i+1 : ℕ):ℚ))

/-- All q copies. -/
def spool (l : Lane) (b j : ℕ) (x : Col → ℚ) (q : ℕ) : Tokens :=
  l.bar b j 0 (stretch x q)

namespace CanSpool

variable {l : Lane} {F : Face} {x : Col → ℚ} {q : ℕ} (h : l.CanSpool F x q)
variable {b j i r : ℕ}
include h

theorem stretch_supp (k) : F.supports (stretch x k) :=
  fun c s => by simp [stretch,h.supp c s]

theorem stretch_aligned (i : ℕ) (c) : Aligned l.n (stretch x i c) := by
  obtain ⟨z,e⟩ := h.aligned c
  exact ⟨i*z,by simp [stretch,e,mul_assoc]⟩

theorem stretch_nonneg (i : ℕ) : 0 ≤ stretch x i :=
  fun _ => mul_nonneg (Nat.cast_nonneg _) (h.nonneg _)

theorem stretch_mono (e : i ≤ r) : stretch x i ≤ stretch x r :=
  fun _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) (h.nonneg _)

theorem width_single (s : F ⊆ l.shape) (b j i) : (l.single b j x i).width = x := by
  unfold single
  rw [width_bar (h.stretch_nonneg i) (h.stretch_mono i.le_succ)
    (h.stretch_aligned i) (h.stretch_aligned _)
    (((h.stretch_supp _).sub (h.stretch_supp _)).mono s)]
  ext; simp [stretch, add_mul]

theorem single_disjoint (n : i ≠ r) : Disjoint (l.single b j x i) (l.single b j x r) := by
  rcases lt_or_gt_of_ne n with e|e
  · exact bar_disjoint (h.stretch_mono (show i+1 ≤ r from e))
  · exact (bar_disjoint (h.stretch_mono (show r+1 ≤ i from e))).symm

theorem single_subset (e : i < q) : l.single b j x i ⊆ l.spool b j x q := by
  unfold single spool
  rw [← bar_union (h.stretch_nonneg _) (h.stretch_mono (show i+1 ≤ q from e)),
    ← bar_union (h.stretch_nonneg i) (h.stretch_mono i.le_succ)]
  exact Finset.subset_union_right.trans Finset.subset_union_left

theorem spool_subset (b j) : l.spool b j x q ⊆ l.cell b j :=
  bar_subset fun c => (h.le c).trans (Nat.cast_le.mpr (by unfold capacity; omega))

theorem spool_fits (b j) : (l.spool b j x q).Fits F :=
  bar_fits fun c s => (h.stretch_supp _ c fun t => s (Face.slot_mem t)).symm

end CanSpool
end Lane

theorem Aligned.mul_mesh {x : ℚ} {n m k : ℕ} (a : Aligned m x) (p : m+k ≤ n) :
    Aligned n (mesh k * x) := by
  obtain ⟨z,rfl⟩ := a
  obtain ⟨i,e⟩ := (Nat.factorial_mul_factorial_dvd_factorial_add m k).trans
    (Nat.factorial_dvd_factorial p)
  refine ⟨z*i,?_⟩
  rw [mesh,mesh,mesh, ← div_eq_mul_inv _ (n.factorial : ℚ), eq_div_iff (factorial_pos n).ne',e]
  push_cast
  field_simp

theorem sqrt_tendsto : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun i => (eventually_ge_atTop (i*i)).mono fun _ => Nat.le_sqrt.mpr

variable {I : Type} {U : UFrame I} {F : Face} {l : I → Lane}

theorem Growing.canSpool (g : Growing U l)
    (d : ℕ) {θ : Col → ℚ} (s : F.supports θ) (p : 0 ≤ θ) :
    ∀ᶠ i in U.f, ∀ k ≤ Nat.sqrt (l i).n,
      (l i).CanSpool F (mesh k • θ) (d*(k*k.factorial)) := by
  have bd : ∀ᶠ n : ℕ in atTop, ∀ c, d * θ c ≤ n := by
    have : ∀ᶠ n : ℕ in atTop, ∀ c ∈ F, d * θ c ≤ n :=
      (eventually_all_finset F).mpr fun c _ =>
        (eventually_ge_atTop ⌈d * θ c⌉₊).mono fun _ e =>
          (Nat.le_ceil _).trans (Nat.cast_le.mpr e)
    filter_upwards [this] with _ t c
    by_cases cF : c ∈ F
    · exact t _ cF
    · simp [s c cF]
  have t := sqrt_tendsto.comp g
  filter_upwards [t.eventually bd,t.eventually s.aligned,t.eventually (eventually_ge_atTop 2)]
    with i b a ge k w
  let m := Nat.sqrt (l i).n
  have ge' : 2 ≤ m := ge
  have mn : m*m ≤ (l i).n := Nat.sqrt_le _
  have h : m+k ≤ (l i).n :=
    (Nat.add_le_add_left w _).trans (by
      rw [←two_mul]; exact (Nat.mul_le_mul_right _ ge').trans mn)
  refine ⟨fun c v => by simp [s c v],
    fun c => mul_nonneg (mesh_pos _).le (p c),
    fun c => (a c).mul_mesh h,
    fun c => ?_⟩
  push_cast
  change _ * (mesh k * θ c) ≤ _
  rw [show (d:ℚ) * (k * k.factorial) * (mesh k * θ c) = k * (d * θ c) by
    rw [mesh]
    field_simp]
  exact (mul_le_mul_of_nonneg_left (b c) (Nat.cast_nonneg k)).trans (by
    exact_mod_cast (Nat.mul_le_mul_right _ w).trans mn)

open Lane

theorem Wallet.neg {y} (h : Wallet U F l y) : Wallet U F l (fun i => - (y i)) :=
  ⟨h.current.mono fun _ a => a.neg,h.grid.mono fun _ a c => (a c).neg,
   h.bound.mono fun _ a c => by simpa using a c⟩

variable {x : I → Col → ℚ} {q : I → ℕ}

theorem Wallet.spool (s : ∀ᶠ i in U.f, (l i).CanSpool F (x i) (q i))
    {m : I → ℕ} (v : ∀ᶠ i in U.f, m i ≤ q i) :
    Wallet U F l (fun i => stretch (x i) (m i)) :=
  ⟨s.mono fun _ h => h.stretch_supp _,s.mono fun _ h => h.stretch_aligned _,
   v.mp (s.mono fun _ h a c => by
     rw [abs_of_nonneg (h.stretch_nonneg _ c)]
     exact (h.stretch_mono a c).trans (h.le c))⟩

theorem Drawer.spool {K r b j} (d : Drawer U K F l r b j)
    (s : ∀ᶠ i in U.f, (l i).CanSpool F (x i) (q i)) :
    Usage U K F r (fun i => (l i).spool (b i) (j i) (x i) (q i)) :=
  d.usage (s.mono fun _ h => h.spool_subset _ _) (s.mono fun _ h => h.spool_fits _ _)
    (Eventually.of_forall fun _ => bar_steps.regular)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
