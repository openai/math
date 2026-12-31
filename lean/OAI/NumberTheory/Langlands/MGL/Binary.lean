module

public import OAI.NumberTheory.Langlands.MGL.Two

/-!
# Binary embeddings

This file adds the upper-left block embedding and the mirabolic decomposition
into the last column and an upper-left block. It uses the two-block API of
`OAI.NumberTheory.Langlands.MGL.Two`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace OAI.NumberTheory.Langlands.MGL

variable {m n : ℕ} {R : Type} [CommRing R]

section Embed

/-- Upper-left embedding. -/
def embedUL (h : m ≤ n) : MGL m R →* MGL n R :=
  (block₂ m (n-m) (Nat.add_sub_of_le h)).comp (MonoidHom.inl _ _)

variable (h : m ≤ n) (g : MGL m R)

lemma embedUL_eq_block₂ {k : ℕ} (e : m + k = n) :
    embedUL h g = block₂ m k e (g, 1) := by
  obtain rfl : k = n-m := by omega
  rfl

lemma embedUL_injective : Function.Injective (embedUL h (R := R)) :=
  fun _ _ e => congr_arg Prod.fst ((block₂_injective (Nat.add_sub_of_le h)) e)

@[simp]
lemma det_embedUL : det (embedUL h g) = det g := by
  simp [embedUL_eq_block₂ h g (Nat.add_sub_of_le h)]

lemma embedUL_apply (i j : Fin n) :
    (embedUL h g).val i j =
      if hij : i.val < m ∧ j.val < m then g.val ⟨i,hij.1⟩ ⟨j,hij.2⟩
      else (1 : Matrix (Fin n) (Fin n) R) i j := by
  let s := Blocks.bin m (n-m) (Nat.add_sub_of_le h)
  rw [embedUL_eq_block₂ h g (Nat.add_sub_of_le h)]
  obtain ⟨k,x,rfl⟩ := s.exists_coord i
  obtain ⟨l,y,rfl⟩ := s.exists_coord j
  rw [← s.slice_apply (block₂ _ _ _ _).val]
  split
  · rename_i hij
    rw [← Blocks.idx_bin_eq_false (Nat.add_sub_of_le h), ← Blocks.idx_bin_eq_false
      (Nat.add_sub_of_le h), Blocks.idx_coord, Blocks.idx_coord] at hij
    obtain ⟨rfl, rfl⟩ := hij
    rw [slice_block₂_ul]
    apply congrArg₂ (fun a b => g.val a b)
    · apply Fin.ext; exact (Blocks.val_coord_bin_false (Nat.add_sub_of_le h) _).symm
    · apply Fin.ext; exact (Blocks.val_coord_bin_false (Nat.add_sub_of_le h) _).symm
  · rename_i hij
    rw [← Blocks.idx_bin_eq_false (Nat.add_sub_of_le h), ← Blocks.idx_bin_eq_false
      (Nat.add_sub_of_le h), Blocks.idx_coord, Blocks.idx_coord] at hij
    rw [← s.slice_apply 1]
    cases k <;> cases l
    · exact (hij ⟨rfl,rfl⟩).elim
    all_goals simp [s, Blocks.slice_one_of_ne]

@[simp]
lemma embedUL_apply_castLE (i j : Fin m) :
    (embedUL h g).val (Fin.castLE h i) (Fin.castLE h j) = g.val i j := by
  rw [embedUL_apply, dite_eq_left]
  · rfl
  · exact ⟨i.isLt,j.isLt⟩

@[simp]
lemma embedUL_refl : embedUL (le_refl m) g = g := by
  ext i j
  exact embedUL_apply_castLE _ _ _ _

@[simp]
lemma embedUL_embedUL {k : ℕ} (h' : n ≤ k) :
    embedUL h' (embedUL h g) = embedUL (h.trans h') g := by
  ext i j
  rw [embedUL_apply, embedUL_apply (h.trans h')]
  split
  · rw [embedUL_apply]
    simp [Matrix.one_apply, Fin.ext_iff]
  · rw [dite_eq_right (by omega)]

lemma embedUL_mem_mirab (hlt : m < n) : embedUL h g ∈ mirab n R := by
  rw [mem_mirab, ← lastRow_one]
  cases n with
  | zero => omega
  | succ n =>
    funext j
    rw [lastRow_apply, lastRow_apply, embedUL_apply, dite_eq_right]
    · rfl
    · simp; omega

end Embed


local notation "s" => Blocks.bin n 1 rfl

lemma coord_bin_castSucc (i : Fin n) : (s).coord false i = i.castSucc :=
  Fin.ext (Blocks.val_coord_bin_false ..)

lemma coord_bin_last (i : Fin 1) : (s).coord true i = Fin.last n := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact Fin.ext (Blocks.val_coord_bin_true ..)

/-- Last column, truncated to omit the bottom entry. -/
def lastCol (g : MGL (n+1) R) : Fin n → R :=
  fun i => g.val i.castSucc (Fin.last n)

lemma lastCol_apply (g : MGL (n+1) R) (i : Fin n) :
    lastCol g i = g.val i.castSucc (Fin.last n) := rfl

lemma slice_eq_replicateCol (g : MGL (n+1) R) :
    (s).slice g.val false true = Matrix.replicateCol (Fin 1) (lastCol g) := by
  ext
  rw [Blocks.slice_apply, coord_bin_castSucc, coord_bin_last]; rfl

lemma lastCol_eq_iff (g : MGL (n+1) R) (x : Fin n → R) :
    lastCol g = x ↔ (s).slice g.val false true = Matrix.replicateCol (Fin 1) x := by
  rw [slice_eq_replicateCol]
  constructor
  · exact congrArg _
  · exact fun h => funext fun i => congrArg (fun A => A i 0) h

section Column

/-- The last-column root subgroup (additive). -/
def column (x : Fin n → R) : MGL (n+1) R :=
  rad₂ n 1 rfl (Matrix.replicateCol _ x)

variable (x y : Fin n → R)

@[simp]
lemma column_zero : column (0 : Fin n → R) = 1 :=
  rad₂_zero _

lemma column_add : column (x + y) = column x * column y :=
  rad₂_add rfl (Matrix.replicateCol _ x) (Matrix.replicateCol _ y)

lemma column_neg : column (-x) = (column x)⁻¹ :=
  rad₂_neg rfl (Matrix.replicateCol _ x)

@[simp]
lemma column_mem_unip : column x ∈ unip (n+1) R :=
  (s).unipotent_le_unip (rad₂_mem_unipotent ..)

@[simp]
lemma column_mem_mirab : column x ∈ mirab (n+1) R :=
  unip_le_mirab (column_mem_unip x)

@[simp]
lemma lastCol_column : lastCol (column x) = x :=
  (lastCol_eq_iff _ _).mpr (slice_rad₂_ur ..)

@[simp]
lemma column_apply_last (i : Fin n) :
    (column x).val i.castSucc (Fin.last n) = x i :=
  congrFun (lastCol_column x) i

@[simp]
lemma column_apply_castSucc (i j : Fin n) :
    (column x).val i.castSucc j.castSucc = (1 : Matrix (Fin n) (Fin n) R) i j := by
  rw [← coord_bin_castSucc, ← coord_bin_castSucc, ← (s).slice_apply (column x).val]
  simp [column]

lemma column_injective : Function.Injective (column (n := n) (R := R)) :=
  (Function.LeftInverse.injective lastCol_column)

@[simp]
lemma det_column : det (column x) = 1 :=
  det_of_mem_unip (column_mem_unip x)

lemma embedUL_mul_column (g : MGL n R) :
    embedUL (Nat.le_succ n) g * column x =
      column (g.val *ᵥ x) * embedUL (Nat.le_succ n) g := by
  rw [embedUL_eq_block₂ _ g (show n + 1 = _ from rfl), column, block₂_mul_rad₂]
  simp only [inv_one, Units.val_one, Matrix.mul_one]
  rfl

end Column

lemma apply_last_of_mem_mirab {g : MGL (n+1) R} (h : g ∈ mirab (n+1) R)
    (j : Fin (n+1)) :
    g.val (Fin.last n) j = (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) (Fin.last n) j := by
  rw [← lastRow_apply, mem_mirab.mp h, ← lastRow_one, lastRow_apply]
  rfl

lemma slice_of_mem_mirab {g : MGL (n+1) R} (h : g ∈ mirab (n+1) R) (i : Bool) :
    (s).slice g.val true i = (s).slice 1 true i := by
  ext
  rw [Blocks.slice_apply, Blocks.slice_apply, coord_bin_last, apply_last_of_mem_mirab h]

lemma mirab_le_parabolic : mirab (n+1) R ≤ (s).parabolic R := by
  intro g h
  rw [mem_bin_parabolic, slice_of_mem_mirab h, Blocks.slice_one_of_ne _ (by decide)]

/-- Upper-left projection on the mirabolic. -/
def mirabProj : mirab (n+1) R →* MGL n R :=
  (MonoidHom.fst _ _).comp ((proj₂ n 1 rfl).comp (Subgroup.inclusion mirab_le_parabolic))

lemma val_mirabProj (g : mirab (n+1) R) :
    (mirabProj g).val = (s).slice g.1.val false false := rfl

lemma mirabProj_apply (g : mirab (n+1) R) (i j : Fin n) :
    (mirabProj g).val i j = g.1.val i.castSucc j.castSucc := by
  rw [val_mirabProj, Blocks.slice_apply, coord_bin_castSucc, coord_bin_castSucc]

/-- Upper-left lift to the mirabolic. -/
def mirabLift : MGL n R →* mirab (n+1) R :=
  (embedUL (Nat.le_succ n)).codRestrict _ fun g =>
    embedUL_mem_mirab _ g (Nat.lt_succ_self n)

@[simp]
lemma coe_mirabLift (g : MGL n R) :
    (mirabLift g).1 = embedUL (Nat.le_succ n) g := rfl

@[simp]
lemma mirabProj_mirabLift (g : MGL n R) : mirabProj (mirabLift g) = g := by
  apply Units.ext
  rw [val_mirabProj, coe_mirabLift, embedUL_eq_block₂ _ g (show n + 1 = _ from rfl)]
  exact slice_block₂_ul ..

/-- The column subgroup in the mirabolic. -/
def mirabColumn : Multiplicative (Fin n → R) →* mirab (n+1) R where
  toFun x := ⟨column x.toAdd, column_mem_mirab x.toAdd⟩
  map_one' := Subtype.ext column_zero
  map_mul' _ _ := Subtype.ext (column_add ..)

@[simp]
lemma coe_mirabColumn (x : Multiplicative (Fin n → R)) :
    (mirabColumn x).1 = column x.toAdd := rfl

@[simp]
lemma mirabProj_mirabColumn (x : Multiplicative (Fin n → R)) :
    mirabProj (mirabColumn x) = 1 :=
  Units.ext (slice_rad₂_ul ..)

lemma mirab_decomp (g : mirab (n+1) R) :
    column (lastCol g.1) * embedUL (Nat.le_succ n) (mirabProj g) = g.1 := by
  rw [embedUL_eq_block₂ _ _ (show n + 1 = _ from rfl), column]
  apply (s).mgl_ext
  rintro (_|_) (_|_) <;>
    simp [Blocks.slice_mul, val_mirabProj, slice_of_mem_mirab g.2, Blocks.slice_one_of_ne,
      ← slice_eq_replicateCol]

lemma det_mirabProj (g : mirab (n+1) R) : det (mirabProj g) = det g.1 := by
  simpa using congrArg det (mirab_decomp g)

@[simp]
lemma lastCol_mul_embedUL (g : MGL (n+1) R) (h : MGL n R) :
    lastCol (g * embedUL (Nat.le_succ n) h) = lastCol g := by
  rw [lastCol_eq_iff, embedUL_eq_block₂ _ _ (show n + 1 = _ from rfl)]
  simp [Blocks.slice_mul, ← slice_eq_replicateCol]

lemma lastCol_mul (g h : mirab (n+1) R) :
    lastCol (g.1 * h.1) = lastCol g.1 + (mirabProj g).val *ᵥ lastCol h.1 := by
  rw [lastCol_eq_iff, Units.val_mul, Blocks.slice_mul, Fintype.sum_bool,
    slice_of_mem_mirab h.2 true, Blocks.slice_one, Matrix.mul_one,
    slice_eq_replicateCol, slice_eq_replicateCol]
  rfl

/-- Column-times-lift coordinates on the mirabolic. -/
def mirabEquiv : mirab (n+1) R ≃ (Fin n → R) × MGL n R where
  toFun g := (lastCol g.1, mirabProj g)
  invFun z := mirabColumn (Multiplicative.ofAdd z.1) * mirabLift z.2
  left_inv g := Subtype.ext (mirab_decomp g)
  right_inv _ := by simp

lemma mirabEquiv_apply (g : mirab (n+1) R) :
    mirabEquiv g = (lastCol g.1, mirabProj g) := rfl

lemma mirabEquiv_symm_apply (z : (Fin n → R) × MGL n R) :
    mirabEquiv.symm z = mirabColumn (Multiplicative.ofAdd z.1) * mirabLift z.2 := rfl

end OAI.NumberTheory.Langlands.MGL
