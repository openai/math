module

public import OAI.NumberTheory.Langlands.Blocks.ParabolicDefs

/-!
# Upper Borels and superdiagonal
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R : Type} [CommRing R]

namespace MGL

/-- Standard upper Borel. -/
abbrev borel (n : ℕ) (R : Type) [CommRing R] :=
  (Blocks.ones n).parabolic R

/-- Upper unitriangular subgroup. -/
abbrev unip (n : ℕ) (R : Type) [CommRing R] :=
  (Blocks.ones n).unipotent R

lemma unip_le_borel : unip n R ≤ borel n R :=
  (Blocks.ones n).unipotent_le_parabolic

lemma mem_borel {g : MGL n R} :
    g ∈ borel n R ↔ ∀ ⦃i j : Fin n⦄, j < i → g.val i j = 0 := by
  simp only [borel, Blocks.mem_parabolic, Blocks.idx_ones]

lemma mem_unip {g : MGL n R} :
    g ∈ unip n R ↔ ∀ ⦃i j : Fin n⦄, j ≤ i →
      g.val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp only [unip, Blocks.mem_unipotent, Blocks.idx_ones]

lemma diag_of_mem_unip {g : MGL n R} (hg : g ∈ unip n R) (i : Fin n) :
    g.val i i = 1 :=
  (mem_unip.mp hg le_rfl).trans (Matrix.one_apply_eq _)

lemma det_of_mem_unip {g : MGL n R} (hg : g ∈ unip n R) : det g = 1 :=
  (Blocks.ones n).det_of_mem_unipotent hg

lemma unip_le_mirab : unip n R ≤ mirab n R := by
  intro g h
  rw [mem_mirab]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    funext j
    rw [lastRow_apply, mem_unip.mp h (Fin.le_last j), Matrix.one_apply, eLast_succ,
      Pi.single_apply]
    simp only [eq_comm]

lemma mem_unip_iff {g : MGL n R} :
    g ∈ unip n R ↔ g ∈ borel n R ∧ ∀ i, g.val i i = 1 := by
  constructor
  · exact fun h => ⟨unip_le_borel h, diag_of_mem_unip h⟩
  · rintro ⟨h,h'⟩
    refine mem_unip.mpr fun i j hij => ?_
    rcases hij.lt_or_eq with hij | rfl
    · rw [mem_borel.mp h hij, Matrix.one_apply_ne hij.ne']
    · rw [h', Matrix.one_apply_eq]

lemma diag_mem_borel (a : Fin n → Rˣ) : diag a ∈ borel n R :=
  mem_borel.mpr fun _ _ h => Matrix.diagonal_apply_ne _ h.ne'

lemma root_mem_unip {i j : Fin n} (h : i < j) (x : R) : root h.ne x ∈ unip n R := by
  refine mem_unip.mpr fun k l hkl => ?_
  have : ¬ (i = k ∧ j = l) := by rintro ⟨rfl,rfl⟩; exact h.not_ge hkl
  simp [Matrix.transvection, Matrix.single, this]

/-- Torus projection. -/
def diagProj : borel n R →* (Fin n → Rˣ) where
  toFun g i := det ((Blocks.ones n).proj g i)
  map_one' := by ext : 1; simp
  map_mul' _ _ := by ext : 1; simp

@[simp]
lemma val_diagProj (g : borel n R) (i : Fin n) :
    (diagProj g i).val = g.1.val i i := by
  change ((Blocks.ones n).proj g i).val.det = _
  rw [Matrix.det_fin_one, Blocks.proj_apply, Blocks.coord_ones]

@[simp]
lemma diagProj_diag (a : Fin n → Rˣ) :
    diagProj ⟨diag a, diag_mem_borel a⟩ = a := by
  ext; simp

lemma det_borel (g : borel n R) : det g.1 = ∏ i, diagProj g i :=
  (Blocks.ones n).det_parabolic g

lemma mem_unip_iff_diagProj (g : borel n R) :
    g.1 ∈ unip n R ↔ diagProj g = 1 := by
  rw [mem_unip_iff, and_iff_right g.2]
  simp [funext_iff, Units.ext_iff]

lemma mul_apply_adjacent {g h : MGL n R} (hg : g ∈ unip n R) (hh : h ∈ unip n R)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    (g * h).val i j = g.val i j + h.val i j := by
  have hne : i ≠ j := by omega
  rw [Units.val_mul, Matrix.mul_apply, ← Finset.sum_subset (s₁ := {j, i}) (by simp)]
  · simp [hne.symm, diag_of_mem_unip hh, diag_of_mem_unip hg]
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases show k < i ∨ j < k by omega with hki | hjk
    · rw [mem_borel.mp (unip_le_borel hg) hki, zero_mul]
    · rw [mem_borel.mp (unip_le_borel hh) hjk, mul_zero]

/-- Sum of entries immediately above the diagonal (defined even outside `unip`). -/
def simpleSum (g : MGL n R) : R :=
  ∑ i, ∑ j, if i.val + 1 = j.val then g.val i j else 0

lemma simpleSum_succ (g : MGL (n+1) R) :
    simpleSum g = ∑ i : Fin n, g.val i.castSucc i.succ := by
  rw [simpleSum, Fin.sum_univ_castSucc]
  have (j : Fin (n+1)) : ¬ (Fin.last n).val + 1 = j.val := by simp; omega
  simp only [this, ite_false, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j : Fin (n+1), if i.succ.val = j.val then g.val i.castSucc j else 0) = _
  simp only [← Fin.ext_iff]
  simp

@[simp]
lemma simpleSum_one : simpleSum (1 : MGL n R) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · exact Matrix.one_apply_ne (by omega)
  · rfl

lemma simpleSum_mul {g h : MGL n R} (hg : g ∈ unip n R) (hh : h ∈ unip n R) :
    simpleSum (g * h) = simpleSum g + simpleSum h := by
  unfold simpleSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i hij; exact mul_apply_adjacent hg hh hij
  · exact (zero_add _).symm

/-- The superdiagonal sum on the upper unitriangular subgroup, as a homomorphism. -/
def superdiag : unip n R →* Multiplicative R where
  toFun g := Multiplicative.ofAdd (simpleSum g.1)
  map_one' := congr_arg Multiplicative.ofAdd simpleSum_one
  map_mul' g h := congr_arg Multiplicative.ofAdd (simpleSum_mul g.2 h.2)

lemma superdiag_apply (g : unip n R) :
    superdiag g = Multiplicative.ofAdd (simpleSum g.1) := rfl

end MGL

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

lemma borel_le_parabolic : MGL.borel n R ≤ s.parabolic R :=
  fun _ hg => s.mem_parabolic.mpr fun _ _ h =>
    MGL.mem_borel.mp hg (lt_of_not_ge fun hn => h.not_ge (s.monotone_idx hn))

lemma unipotent_le_unip : s.unipotent R ≤ MGL.unip n R :=
  fun _ hg => MGL.mem_unip.mpr fun _ _ h =>
    s.mem_unipotent.mp hg (s.monotone_idx h)

@[simp]
lemma diag_mem_parabolic (a : Fin n → Rˣ) :
    MGL.diag a ∈ s.parabolic R :=
  s.borel_le_parabolic (MGL.diag_mem_borel a)

end Blocks

end OAI.NumberTheory.Langlands
