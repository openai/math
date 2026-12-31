module

public import OAI.NumberTheory.Langlands.MGL.Binary
public import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Binary block lemmas
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.MGL

open scoped Matrix

variable {m n : ℕ} {R : Type} [CommRing R]

section Two

variable {a b : ℕ} (h : a + b = n) (d : MGL a R × MGL b R)

lemma transpose_block₂ :
    transpose (block₂ a b h d) = block₂ a b h (transpose d.1, transpose d.2) := by
  rw [block₂_apply, block₂_apply, Blocks.transpose_block]
  congr 1
  exact funext fun | false => rfl | true => rfl

lemma contragredient_block₂ :
    contragredient (block₂ a b h d) = block₂ a b h (contragredient d.1, contragredient d.2) := by
  rw [contragredient_apply, ← map_inv, transpose_block₂]; rfl

@[simp]
lemma simpleSum_block₂ : simpleSum (block₂ a b h d) = simpleSum d.1 + simpleSum d.2 := by
  simp [block₂_apply, add_comm]

@[simp]
lemma block₂_mem_borel :
    block₂ a b h d ∈ borel n R ↔ d.1 ∈ borel a R ∧ d.2 ∈ borel b R := by
  simp [block₂_apply]

@[simp]
lemma block₂_mem_unip :
    block₂ a b h d ∈ unip n R ↔ d.1 ∈ unip a R ∧ d.2 ∈ unip b R := by
  simp [block₂_apply]

lemma det_eq_prod_proj₂ (g : (Blocks.bin a b h).parabolic R) :
    det g.1 = det (proj₂ a b h g).1 * det (proj₂ a b h g).2 := by
  rw [(Blocks.bin a b h).det_parabolic, Fintype.prod_bool, mul_comm]; rfl

end Two

section Embed

variable (h : m ≤ n) (g : MGL m R)

lemma transpose_embedUL : transpose (embedUL h g) = embedUL h (transpose g) := by
  simp [embedUL_eq_block₂ h _ (Nat.add_sub_of_le h), transpose_block₂]

lemma contragredient_embedUL :
    contragredient (embedUL h g) = embedUL h (contragredient g) := by
  rw [contragredient_apply, ← map_inv, transpose_embedUL]; rfl

@[simp]
lemma simpleSum_embedUL : simpleSum (embedUL h g) = simpleSum g := by
  simp [embedUL_eq_block₂ h _ (Nat.add_sub_of_le h)]

@[simp]
lemma embedUL_mem_borel : embedUL h g ∈ borel n R ↔ g ∈ borel m R := by
  simp [embedUL_eq_block₂ h _ (Nat.add_sub_of_le h)]

@[simp]
lemma embedUL_mem_unip : embedUL h g ∈ unip n R ↔ g ∈ unip m R := by
  simp [embedUL_eq_block₂ h _ (Nat.add_sub_of_le h)]

lemma embedUL_root {i j : Fin m} (hij : i ≠ j) (x : R) :
    embedUL h (root hij x) =
      root (show i.castLE h ≠ j.castLE h by simpa [Fin.ext_iff] using hij) x := by
  ext k l
  rw [embedUL_apply, root_apply]
  split
  · rw [root_apply]
    simp [Fin.ext_iff]
  · rename_i hkl
    rw [Matrix.one_apply, ite_eq_right (show ¬ (k = i.castLE h ∧ l = j.castLE h) by
      rintro ⟨rfl,rfl⟩; exact hkl ⟨i.isLt,j.isLt⟩), add_zero]

end Embed

@[simp]
lemma embedUL_apply_castSucc (g : MGL n R) (i j : Fin n) :
    (embedUL (Nat.le_succ n) g).val i.castSucc j.castSucc = g.val i j :=
  embedUL_apply_castLE ..

lemma simpleSum_column_succ (x : Fin (n+1) → R) :
    simpleSum (column x) = x (Fin.last n) := by
  rw [simpleSum_succ, Fin.sum_univ_castSucc, Fin.succ_last, column_apply_last,
    Finset.sum_eq_zero, zero_add]
  intro i _
  rw [← Fin.castSucc_succ, column_apply_castSucc, Matrix.one_apply_ne (by simp [Fin.ext_iff])]

lemma simpleSum_column (x : Fin n → R) :
    simpleSum (column x) = eLast n R ⬝ᵥ x := by
  cases n with
  | zero => simp [simpleSum_succ, dotProduct]
  | succ n => simp [eLast_succ, simpleSum_column_succ]

lemma mirab_mem_unip_iff (g : mirab (n+1) R) :
    g.1 ∈ unip (n+1) R ↔ mirabProj g ∈ unip n R := by
  nth_rw 1 [← mirab_decomp g]
  rw [(unip (n+1) R).mul_mem_cancel_left (column_mem_unip _), embedUL_mem_unip]

lemma mirab_simpleSum (g : mirab (n+1) R) :
    simpleSum g.1 = eLast n R ⬝ᵥ lastCol g.1 + simpleSum (mirabProj g) := by
  -- split superdiagonal directly; formula holds even off N
  cases n with
  | zero => simp [dotProduct, simpleSum]
  | succ n =>
    rw [simpleSum_succ, Fin.sum_univ_castSucc, Fin.succ_last, add_comm, simpleSum_succ,
      eLast_succ]
    simp [lastCol_apply, mirabProj_apply]

end OAI.NumberTheory.Langlands.MGL
