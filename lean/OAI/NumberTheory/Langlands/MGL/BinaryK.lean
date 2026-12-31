module

public import OAI.NumberTheory.Langlands.Blocks.UnipotentK
public import OAI.NumberTheory.Langlands.MGL.Binary

/-!
# Maximal compact and levels for two-block constructions
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {a b n : ℕ}
variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

lemma block₂_mem_maxK (h : a + b = n) (d : MGL a K × MGL b K) :
    block₂ a b h d ∈ maxK n K ↔ d.1 ∈ maxK a K ∧ d.2 ∈ maxK b K := by
  rw [block₂_apply, Blocks.block_mem_maxK, Bool.forall_bool]
  rfl

lemma embedUL_mem_maxK (h : a ≤ n) (g : MGL a K) :
    embedUL h g ∈ maxK n K ↔ g ∈ maxK a K := by
  rw [embedUL_eq_block₂ _ _ (Nat.add_sub_of_le h), block₂_mem_maxK]
  simp

lemma mirabProj_mem_maxK (g : mirab (n+1) K) (hg : g.val ∈ maxK (n+1) K) :
    mirabProj g ∈ maxK n K :=
  (Blocks.bin n 1 rfl).proj_mem_maxK ⟨_, mirab_le_parabolic g.prop⟩ hg false

variable [IsUltrametricDist K] {m : ℕ}

lemma block₂_mem_congrK (h : a + b = n) (d : MGL a K × MGL b K) :
    block₂ a b h d ∈ congrK n K m ↔ d.1 ∈ congrK a K m ∧ d.2 ∈ congrK b K m := by
  rw [block₂_apply, Blocks.block_mem_congrK, Bool.forall_bool]
  rfl

lemma embedUL_mem_congrK (h : a ≤ n) (g : MGL a K) :
    embedUL h g ∈ congrK n K m ↔ g ∈ congrK a K m := by
  rw [embedUL_eq_block₂ _ _ (Nat.add_sub_of_le h), block₂_mem_congrK]
  simp

lemma mirabProj_mem_congrK (g : mirab (n+1) K) (hg : g.val ∈ congrK (n+1) K m) :
    mirabProj g ∈ congrK n K m :=
  (Blocks.bin n 1 rfl).proj_mem_congrK ⟨_, mirab_le_parabolic g.prop⟩ hg false

lemma rad₂_mem_congrK (h : a + b = n) (X : Matrix (Fin a) (Fin b) K) :
    rad₂ a b h X ∈ congrK n K m ↔ ∀ i j, ‖X i j‖ ≤ ‖(uniformizer K : K)‖ ^ m := by
  rw [(Blocks.bin a b h).unipotent_mem_congrK (rad₂_mem_unipotent h X)]
  have e (i : Fin a) (j : Fin b) :=
    (Blocks.bin a b h).slice_apply (rad₂ a b h X).val false true i j
  simp only [slice_rad₂_ur] at e
  constructor
  · intro H i j
    rw [e]
    exact H _ _ (by simp)
  · intro H i j hij
    obtain ⟨k,x,rfl⟩ := (Blocks.bin a b h).exists_coord i
    obtain ⟨l,y,rfl⟩ := (Blocks.bin a b h).exists_coord j
    rw [Blocks.idx_coord, Blocks.idx_coord] at hij
    obtain ⟨rfl,rfl⟩ := (show ∀ k l : Bool, k < l → k = false ∧ l = true from by decide) _ _ hij
    rw [← e]
    exact H ..

lemma rad₂_mem_maxK (h : a + b = n) (X : Matrix (Fin a) (Fin b) K) :
    rad₂ a b h X ∈ maxK n K ↔ ∀ i j, ‖X i j‖ ≤ 1 := by
  simpa using rad₂_mem_congrK (m := 0) h X

lemma column_mem_congrK (x : Fin n → K) :
    column x ∈ congrK (n+1) K m ↔ ‖x‖ ≤ ‖(uniformizer K : K)‖ ^ m := by
  rw [column, rad₂_mem_congrK, pi_norm_le_iff_of_nonneg (by positivity)]
  simp

lemma column_mem_maxK (x : Fin n → K) :
    column x ∈ maxK (n+1) K ↔ ‖x‖ ≤ 1 := by
  simpa using column_mem_congrK (m := 0) x

end OAI.NumberTheory.Langlands.MGL
