module

public import OAI.NumberTheory.Langlands.MGL.BinaryMap
public import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.Decompose

/-!
# The chain of radicals

Matrix algebra for mirabolic expansion by successive column Fourier coefficients.
`V h R` for `h : k ≤ n` is the standard unipotent radical of block sizes k,1,...,1.
The steps k→k+1 split via the (k+1)-st column.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.Mir

variable {n k : ℕ} {R : Type} [CommRing R]
open scoped Matrix

def front (h : k ≤ n) : Blocks n (Fin (n-k+1)) where
  size i := if i = 0 then k else 1
  total := by
    rw [Fin.sum_univ_succ]
    simpa using Nat.add_sub_of_le h

section
variable (h : k ≤ n)

theorem idx_zero (i : Fin n) : (front h).idx i = 0 ↔ i.val < k := by
  let s := front h
  have hv : s.offset 0 = 0 := by simp [Blocks.offset]
  have hs : s.size 0 = k := by simp [s,front]
  rw [s.idx_eq_iff]
  constructor
  · rintro ⟨x,rfl⟩
    rw [Blocks.val_coord, hv, zero_add]
    exact lt_of_lt_of_eq x.isLt hs
  · intro hi
    refine ⟨⟨i, by rwa [hs]⟩, Fin.ext ?_⟩
    rw [Blocks.val_coord, hv, zero_add]

theorem idx_le (i j : Fin n) :
    (front h).idx i ≤ (front h).idx j ↔ i ≤ j ∨ i.val < k := by
  let s := front h
  constructor
  · intro hij
    rcases le_total i j with hij' | hij'
    · exact .inl hij'
    by_cases hi : s.idx i = 0
    · exact .inr ((idx_zero h i).mp hi)
    have he : s.idx j = s.idx i := le_antisymm (s.monotone_idx hij') hij
    obtain ⟨a,x,rfl⟩ := s.exists_coord i
    rw [s.idx_coord] at he hi
    obtain ⟨y,rfl⟩ := (s.idx_eq_iff ..).mp he
    have hs : s.size a = 1 := ite_eq_right hi
    exact .inl ((s.coord_le_coord).mpr (by omega))
  · rintro (hij | hi)
    · exact s.monotone_idx hij
    · rw [(idx_zero h i).mpr hi]; exact Fin.zero_le _

abbrev V (h : k ≤ n) (R : Type) [CommRing R] := (front h).unipotent R

theorem le_unip : V h R ≤ unip n R := (front h).unipotent_le_unip

theorem mem_V {u : MGL n R} :
    u ∈ V h R ↔ ∀ i j, (j ≤ i ∨ j.val < k) →
      u.val i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [Blocks.mem_unipotent]
  simp only [idx_le]

theorem V_one (h : 1 ≤ n) : V h R = unip n R := by
  refine le_antisymm (le_unip h) fun u hu => ?_
  exact (mem_V h).mpr fun i j hji => mem_unip.mp hu (by omega)

theorem V_top {u : MGL n R} (hu : u ∈ V (le_refl n) R) : u = 1 := by
  ext i j
  exact (mem_V _).mp hu i j (.inr j.isLt)

theorem embed_mem (g : MGL k R) : embedUL h g ∈ (front h).parabolic R := by
  refine (front h).mem_parabolic.mpr fun i j hji => ?_
  have hni := mt (idx_le h i j).mpr hji.not_ge
  rw [embedUL_apply, dite_eq_right (by omega), Matrix.one_apply_ne (by omega)]

theorem conj_embed (g : MGL k R) {u : MGL n R} (hu : u ∈ V h R) :
    embedUL h g * u * (embedUL h g)⁻¹ ∈ V h R :=
  (front h).conj_mem_unipotent (embed_mem h g) hu

/-- Block sizes k,n-k. -/
abbrev two (h : k ≤ n) := Blocks.bin k (n-k) (Nat.add_sub_of_le h)

theorem two_le_V : (two h).unipotent R ≤ V h R := by
  intro u hu
  rw [Blocks.mem_unipotent] at hu
  rw [mem_V]
  rintro i j (hji | hj)
  · exact hu ((two h).monotone_idx hji)
  · apply hu
    rw [(Blocks.idx_bin_eq_false _ _).mpr hj]
    exact Bool.false_le _

end

/-! ## The single column -/

section
variable (h : k + 1 ≤ n)

theorem pre (h : k + 1 ≤ n) : k ≤ n := Nat.le_of_succ_le h

theorem V_le : V h R ≤ V (pre h) R := by
  intro u hu
  rw [mem_V] at *
  intro i j hj
  exact hu i j (by omega)

def col (h : k + 1 ≤ n) (x : Fin k → R) : MGL n R :=
  embedUL h (column x)

variable (x : Fin k → R)

@[simp] theorem col_zero : col h (0 : Fin k → R) = 1 := by simp [col]

theorem col_add (y) : col h (x + y) = col h x * col h y := by
  simp [col, column_add]

theorem col_map {T : Type} [CommRing T] (f : R →+* T) :
    map f (col h x) = col h (fun i => f (x i)) := by
  rw [col, map_embedUL, map_column]; rfl

theorem col_continuous [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (col h (R := R)) :=
  (continuous_embedUL h).comp continuous_column

theorem col_mem_unip : col h x ∈ unip n R :=
  (embedUL_mem_unip ..).mpr (column_mem_unip _)

theorem col_lt {i j : Fin n} (hij : i < j) :
    (col h x).val i j =
      if hj : j.val = k then x ⟨i, by omega⟩ else 0 := by
  rw [col, embedUL_apply]
  by_cases hj : j.val = k
  · rw [dite_eq_left (by omega), dite_eq_left hj]
    obtain rfl : j = ⟨k,h⟩ := Fin.ext hj
    exact column_apply_last x ⟨i, by omega⟩
  · rw [dite_eq_right hj]
    split
    · exact (column_apply_castSucc x ⟨i, by omega⟩ ⟨j, by omega⟩).trans
        (Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega))
    · exact Matrix.one_apply_ne hij.ne

theorem col_mem : col h x ∈ V (pre h) R := by
  rw [mem_V]
  intro i j hj
  rcases le_or_gt j i with hji | hij
  · exact mem_unip.mp (col_mem_unip h x) hji
  rw [col_lt h x hij, dite_eq_right (by omega), Matrix.one_apply_ne hij.ne]

theorem embed_mul_col (g : MGL k R) :
    embedUL (pre h) g * col h x =
      col h (g.val *ᵥ x) * embedUL (pre h) g := by
  simp only [col, ← embedUL_embedUL k.le_succ g h, ← map_mul]
  rw [embedUL_mul_column]

/-- Split off a column. -/
theorem V_split {u : MGL n R} (hu : u ∈ V (pre h) R) :
    ∃ v ∈ V h R, ∃ x, v * col h x = u := by
  let x (i : Fin k) := u.val (i.castLE (pre h)) ⟨k,h⟩
  let s := front h
  refine ⟨u * (col h x)⁻¹, ?_, x, inv_mul_cancel_right _ _⟩
  let a : s.parabolic R :=
    ⟨u, s.borel_le_parabolic (unip_le_borel (le_unip (pre h) hu))⟩
  let b : s.parabolic R :=
    ⟨col h x, embed_mem h (column x)⟩
  have entry (i j : Fin n) (he : s.idx i = s.idx j) :
      a.1.val i j = b.1.val i j := by
    change u.val i j = _
    have hb := (mem_V _).mp (col_mem h x) i j
    by_cases hj : j ≤ i ∨ j.val < k
    · exact ((mem_V _).mp hu i j hj).trans (hb hj).symm
    have hk := (idx_le h j i).mp he.ge
    obtain rfl : j = ⟨k,h⟩ := Fin.ext (by change j.val = k; omega)
    change _ = (col h x).val _ _
    rw [col_lt h x (by omega), dite_eq_left rfl]
    rfl
  have hab : s.proj a = s.proj b := by
    funext i
    ext k l
    rw [s.proj_apply, s.proj_apply]
    exact entry _ _ (by simp)
  apply (s.mem_unipotent_iff_proj (a * b⁻¹)).mpr
  rw [map_mul, map_inv, hab, mul_inv_cancel]

end

/-! ## The partial Whittaker character -/

/-- Sum above diagonal, restricted to columns indexed k and higher (zero-based). -/
def late (k : ℕ) (u : MGL n R) : R :=
  ∑ i, ∑ j, if i.val + 1 = j.val ∧ k ≤ j.val then u.val i j else 0

theorem late_continuous [TopologicalSpace R] [IsTopologicalRing R] (k : ℕ) :
    Continuous (late (n := n) (R := R) k) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases h : i.val + 1 = j.val ∧ k ≤ j.val
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]; exact continuous_const

theorem late_map {T : Type} [CommRing T] (f : R →+* T) (k : ℕ) (u : MGL n R) :
    late k (map f u) = f (late k u) := by
  simp [late, apply_ite f]

theorem late_mul {u v : MGL n R} (hu : u ∈ unip n R) (hv : v ∈ unip n R) (k : ℕ) :
    late k (u * v) = late k u + late k v := by
  simp only [late, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    exact mul_apply_adjacent hu hv h.1
  · exact (zero_add _).symm

theorem late_V (h : k ≤ n) {u : MGL n R} (hu : u ∈ V h R) :
    late k u = simpleSum u := by
  unfold late simpleSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : k ≤ j.val
  · simp [hj]
  · rw [ite_eq_right (by omega)]
    split
    · rw [(mem_V h).mp hu i j (by omega), Matrix.one_apply_ne (by omega)]
    · rfl

theorem late_two (h : k ≤ n) {u : MGL n R} (hu : u ∈ (two h).unipotent R) :
    late (k+1) u = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · have hi : (two h).idx i = true := (Blocks.idx_bin_eq_true ..).mpr (by omega)
    have hji : (two h).idx j ≤ (two h).idx i := by simp [hi]
    rw [(two h).mem_unipotent.mp hu hji, Matrix.one_apply_ne (by omega)]
  · rfl

section
variable (h : k + 1 ≤ n)

theorem simpleSum_col (x : Fin k → R) :
    simpleSum (col h x) = eLast k R ⬝ᵥ x := by
  rw [col, simpleSum_embedUL, simpleSum_column]

theorem late_col (x : Fin k → R) : late (k+1) (col h x) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · rw [col_lt h x (by omega), dite_eq_right (by omega)]
  · rfl

theorem simpleSum_conj {g : MGL (k+1) R} (hg : g ∈ mirab (k+1) R)
    {u : MGL n R} (hu : u ∈ V h R) :
    simpleSum (embedUL h g * u * (embedUL h g)⁻¹) = simpleSum u := by
  rw [← late_V h (conj_embed h g hu), ← late_V h hu, ← map_inv]
  unfold late
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  swap; · rfl
  have hj (l : Fin n) :
      (embedUL h (g⁻¹)).val l j = (1 : Matrix (Fin n) (Fin n) R) l j := by
    rw [embedUL_apply, dite_eq_right (by omega)]
  have hi (l : Fin n) :
      (embedUL h g).val i l = (1 : Matrix (Fin n) (Fin n) R) i l := by
    rw [embedUL_apply]
    split
    · obtain rfl : i = ⟨k,h⟩ := Fin.ext (by dsimp; omega)
      rename_i hl
      change g.val (Fin.last k) ⟨l,hl.2⟩ = _
      rw [apply_last_of_mem_mirab hg]
      simp [Matrix.one_apply, Fin.ext_iff]
    · rfl
  simp only [Units.val_mul, Matrix.mul_apply, hi, hj]
  simp [Matrix.one_apply]

end
end OAI.NumberTheory.Langlands.MGL.Mir
