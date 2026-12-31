module

public import OAI.NumberTheory.Langlands.MGL.BasicLemmas
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Relations of blocks and Borels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {R : Type} [CommRing R]

namespace Blocks

open MGL

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable (d : ∀ i, MGL (s.size i) R)

lemma mem_borel_iff_proj (g : s.parabolic R) :
    g.1 ∈ borel n R ↔ ∀ i, s.proj g i ∈ borel (s.size i) R := by
  simp only [mem_borel, proj_apply]
  constructor
  · exact fun hg i _ _ h => hg (s.coord_lt_coord.mpr h)
  · intro hg x y h
    rcases (s.monotone_idx h.le).lt_or_eq with hij|hij
    · exact s.mem_parabolic.mp g.2 hij
    · obtain ⟨i,x,rfl⟩ := s.exists_coord x
      rw [idx_coord] at hij
      obtain ⟨y,rfl⟩ := (s.idx_eq_iff _ _).mp hij
      exact hg i (s.coord_lt_coord.mp h)

lemma mem_unip_iff_proj (g : s.parabolic R) :
    g.1 ∈ unip n R ↔ ∀ i, s.proj g i ∈ unip (s.size i) R := by
  simp only [mem_unip_iff, forall_and, proj_apply, mem_borel_iff_proj]
  apply and_congr_right'
  constructor
  · exact fun h i x => h _
  · intro h x
    obtain ⟨i,x,rfl⟩ := s.exists_coord x
    exact h i x

@[simp]
lemma block_mem_borel :
    s.block d ∈ borel n R ↔ ∀ i, d i ∈ borel (s.size i) R := by
  simpa using s.mem_borel_iff_proj (s.blockP d)

@[simp]
lemma block_mem_unip :
    s.block d ∈ unip n R ↔ ∀ i, d i ∈ unip (s.size i) R := by
  simpa using s.mem_unip_iff_proj (s.blockP d)

@[simp]
lemma simpleSum_block :
    simpleSum (s.block d) = ∑ i, simpleSum (d i) := by
  rw [simpleSum, s.sum_coord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simpleSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [s.sum_coord, Finset.sum_eq_single i]
  · simp [block_apply, val_coord, add_assoc]
  · intro j _ h
    simp [block_apply_of_ne s d h.symm]
  · simp

lemma diag_eq_block (a : Fin n → Rˣ) :
    diag a = s.block (fun i => diag (a ∘ s.coord i)) := by
  ext x y
  obtain ⟨i,x,rfl⟩ := s.exists_coord x
  obtain ⟨j,y,rfl⟩ := s.exists_coord y
  by_cases h : i = j
  · subst j
    rw [block_apply]
    simp [Matrix.diagonal_apply]
  · rw [block_apply_of_ne _ _ h]
    simp [s.coord_ne_of_ne h]

lemma scalar_eq_block (z : Rˣ) :
    scalar (Fin n) z = s.block (fun _ => scalar _ z) :=
  s.diag_eq_block (fun _ => z)

lemma root_mem_parabolic {i j : Fin n} (hij : i ≠ j) (h : s.idx i ≤ s.idx j) (x : R) :
    root hij x ∈ s.parabolic R := by
  refine s.mem_parabolic.mpr fun k l hkl => ?_
  rw [root_apply, ite_eq_right (by rintro rfl; simp at hkl), ite_eq_right, add_zero]
  rintro ⟨rfl,rfl⟩; exact hkl.not_ge h

lemma root_mem_unipotent {i j : Fin n} (h : s.idx i < s.idx j) (x : R) :
    root (ne_of_apply_ne _ h.ne) x ∈ s.unipotent R := by
  refine s.mem_unipotent.mpr fun k l hkl => ?_
  rw [root_apply, Matrix.one_apply, add_eq_left, ite_eq_right]
  rintro ⟨rfl,rfl⟩; exact h.not_ge hkl

lemma root_eq_block (i : ι) {x y : Fin (s.size i)} (h : x ≠ y) (r : R) :
    root ((s.coord_injective i).ne h) r = s.block (Pi.mulSingle i (root h r)) := by
  ext a b
  obtain ⟨j,a,rfl⟩ := s.exists_coord a
  obtain ⟨k,b,rfl⟩ := s.exists_coord b
  rw [root_apply]
  by_cases hjk : j = k
  · subst k
    rw [block_apply]
    by_cases hij : j = i
    · subst j; rw [Pi.mulSingle_eq_same, root_apply]; simp
    · rw [Pi.mulSingle_eq_of_ne hij]
      simp [Matrix.one_apply, s.coord_ne_of_ne hij]
  · rw [block_apply_of_ne _ _ hjk, ite_eq_right (s.coord_ne_of_ne hjk a b), ite_eq_right, add_zero]
    rintro ⟨h₁,h₂⟩
    apply hjk
    exact Eq.trans (by simpa using congrArg s.idx h₁ : j = i)
      (by simpa using congrArg s.idx h₂.symm)

end Blocks

namespace MGL

lemma simpleSum_root {i j : Fin n} (h : i ≠ j) (x : R) :
    simpleSum (root h x) = if i.val + 1 = j.val then x else 0 := by
  rw [simpleSum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [root_apply_same]
    · intro k _ hk
      split
      · rw [root_apply, ite_eq_right (by omega)]; simp [hk]
      · rfl
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun _ _ => ?_
    split
    · rw [root_apply, ite_eq_right (by omega)]; simp [hk]
    · rfl
  · simp

@[simp]
lemma simpleSum_diag (a : Fin n → Rˣ) : simpleSum (diag a) = 0 := by
  refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
  split
  · exact Matrix.diagonal_apply_ne _ (by omega)
  · rfl

lemma lastRow_mul_of_mem_mirab {g : MGL n R} (hg : g ∈ mirab n R) (h : MGL n R) :
    lastRow (g * h) = lastRow h := by
  rw [lastRow_mul, mem_mirab.mp hg]; rfl

lemma lastRow_mul_of_mem_unip {g : MGL n R} (hg : g ∈ unip n R) (h : MGL n R) :
    lastRow (g * h) = lastRow h :=
  lastRow_mul_of_mem_mirab (unip_le_mirab hg) _

end MGL

end OAI.NumberTheory.Langlands
