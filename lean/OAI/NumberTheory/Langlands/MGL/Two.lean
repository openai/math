module

public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Two-block groups

`MGL.block₂`, `MGL.proj₂`, and `MGL.rad₂` (the additive parametrization of the
upper-right unipotent radical). To prove matrix identities, apply
`(Blocks.bin a b h).mgl_ext`, split the two `Bool` indices into cases, and
use `Blocks.slice_mul`. (Note: `simp` with `Fintype.sum_bool` puts the term
indexed by `true` first.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

variable {a b n : ℕ} {R : Type} [CommRing R]

/-- The product as a two-item family. -/
def pairEquiv (a b : ℕ) {n : ℕ} (h : a + b = n) :
    MGL a R × MGL b R ≃* (∀ i, MGL ((Blocks.bin a b h).size i) R) where
  toFun g := @Bool.rec (fun i => MGL ((Blocks.bin a b h).size i) R) g.1 g.2
  invFun g := (g false, g true)
  left_inv _ := rfl
  right_inv _ := funext fun | false => rfl | true => rfl
  map_mul' _ _ := funext fun | false => rfl | true => rfl

/-- Two-block diagonal. -/
def block₂ (a b : ℕ) {n : ℕ} (h : a + b = n) :
    MGL a R × MGL b R →* MGL n R :=
  (Blocks.bin a b h).block.comp (pairEquiv a b h).toMonoidHom

/-- Two-block Levi projection. -/
def proj₂ (a b : ℕ) {n : ℕ} (h : a + b = n) :
    (Blocks.bin a b h).parabolic R →* MGL a R × MGL b R :=
  (pairEquiv a b h).symm.toMonoidHom.comp (Blocks.bin a b h).proj

variable (h : a + b = n)

local notation "s" => Blocks.bin a b h

section Levi

variable (d : MGL a R × MGL b R)

@[simp] lemma pairEquiv_false : pairEquiv a b h d false = d.1 := rfl
@[simp] lemma pairEquiv_true : pairEquiv a b h d true = d.2 := rfl

lemma block₂_apply : block₂ a b h d = (s).block (pairEquiv a b h d) := rfl

@[simp] lemma block₂_mem_parabolic : block₂ a b h d ∈ (s).parabolic R :=
  (s).block_mem_parabolic _

@[simp] lemma block₂_mem_lower : block₂ a b h d ∈ (s).lower R :=
  (s).block_mem_lower _

@[simp]
lemma slice_block₂_ul : (s).slice (block₂ a b h d).val false false = d.1.val :=
  (s).slice_block _ _

@[simp]
lemma slice_block₂_ur : (s).slice (block₂ a b h d).val false true = 0 :=
  (s).slice_block_of_ne _ (by decide)

@[simp]
lemma slice_block₂_ll : (s).slice (block₂ a b h d).val true false = 0 :=
  (s).slice_block_of_ne _ (by decide)

@[simp]
lemma slice_block₂_lr : (s).slice (block₂ a b h d).val true true = d.2.val :=
  (s).slice_block _ _

@[simp]
lemma det_block₂ : det (block₂ a b h d) = det d.1 * det d.2 := by
  simp [block₂_apply, mul_comm]

lemma proj₂_apply (g : (s).parabolic R) :
    proj₂ a b h g = ((s).proj g false, (s).proj g true) := rfl

lemma val_proj₂_fst (g : (s).parabolic R) :
    (proj₂ a b h g).1.val = (s).slice g.1.val false false := rfl

lemma val_proj₂_snd (g : (s).parabolic R) :
    (proj₂ a b h g).2.val = (s).slice g.1.val true true := rfl

@[simp]
lemma proj₂_block₂ : proj₂ a b h ⟨block₂ a b h d, block₂_mem_parabolic h d⟩ = d :=
  Prod.ext (Units.ext (slice_block₂_ul ..)) (Units.ext (slice_block₂_lr ..))

lemma block₂_injective : Function.Injective (block₂ a b h (R := R)) :=
  (s).block_injective.comp (pairEquiv a b h).injective

lemma mem_bin_parabolic {g : MGL n R} :
    g ∈ (s).parabolic R ↔ (s).slice g.val true false = 0 := by
  simp [Blocks.mem_parabolic_iff_slice]

lemma mem_bin_unipotent_iff_proj₂ (g : (s).parabolic R) :
    g.1 ∈ (s).unipotent R ↔ proj₂ a b h g = 1 := by
  rw [Blocks.mem_unipotent_iff_proj]
  change _ ↔ (pairEquiv a b h).symm ((s).proj g) = 1
  simp

end Levi

section RawRadical

variable (X Y : Matrix (Fin a) (Fin b) R)

/-- Matrix for the additive upper-right parametrization. -/
def radMat (X : Matrix (Fin a) (Fin b) R) : Matrix (Fin n) (Fin n) R :=
  (s).ofSlices fun
    | false, false => 1
    | false, true => X
    | true, false => 0
    | true, true => 1

lemma radMat_zero : radMat h (0 : Matrix (Fin a) (Fin b) R) = 1 := by
  apply (s).ext_slice
  rintro (_|_) (_|_) <;> simp [radMat, Blocks.slice_one_of_ne]

lemma radMat_add : radMat h (X + Y) = radMat h X * radMat h Y := by
  apply (s).ext_slice
  rintro (_|_) (_|_) <;> simp [radMat, Blocks.slice_mul]

end RawRadical

/-- Upper-right rectangular block in the radical. -/
def rad₂ (a b : ℕ) {n : ℕ} (h : a + b = n) (X : Matrix (Fin a) (Fin b) R) :
    MGL n R where
  val := radMat h X
  inv := radMat h (-X)
  val_inv := by rw [← radMat_add, add_neg_cancel, radMat_zero]
  inv_val := by rw [← radMat_add, neg_add_cancel, radMat_zero]

variable (X Y : Matrix (Fin a) (Fin b) R)

lemma val_rad₂ : (rad₂ a b h X).val = radMat h X := rfl

@[simp] lemma rad₂_zero : rad₂ a b h (R := R) 0 = 1 :=
  Units.ext (radMat_zero h)

lemma rad₂_add : rad₂ a b h (X + Y) = rad₂ a b h X * rad₂ a b h Y :=
  Units.ext (radMat_add h X Y)

lemma rad₂_neg : rad₂ a b h (-X) = (rad₂ a b h X)⁻¹ :=
  Units.ext rfl

@[simp]
lemma slice_rad₂_ul : (s).slice (rad₂ a b h X).val false false = 1 := by
  rw [val_rad₂, radMat, Blocks.slice_ofSlices]

@[simp]
lemma slice_rad₂_ur : (s).slice (rad₂ a b h X).val false true = X := by
  rw [val_rad₂, radMat, Blocks.slice_ofSlices]

@[simp]
lemma slice_rad₂_ll : (s).slice (rad₂ a b h X).val true false = 0 := by
  rw [val_rad₂, radMat, Blocks.slice_ofSlices]

@[simp]
lemma slice_rad₂_lr : (s).slice (rad₂ a b h X).val true true = 1 := by
  rw [val_rad₂, radMat, Blocks.slice_ofSlices]

@[simp]
lemma rad₂_mem_parabolic : rad₂ a b h X ∈ (s).parabolic R :=
  (mem_bin_parabolic h).mpr (slice_rad₂_ll h X)

@[simp]
lemma rad₂_mem_unipotent : rad₂ a b h X ∈ (s).unipotent R := by
  simp [Blocks.mem_unipotent_iff_slice]

lemma rad₂_slice {g : MGL n R} (hg : g ∈ (s).unipotent R) :
    rad₂ a b h ((s).slice g.val false true) = g := by
  rw [Blocks.mem_unipotent_iff_slice, mem_bin_parabolic] at hg
  apply (s).mgl_ext
  rintro (_|_) (_|_) <;> simp [hg.1,hg.2]

lemma rad₂_injective : Function.Injective (rad₂ a b h (R := R)) := by
  intro X Y hxy
  rw [← slice_rad₂_ur h X, ← slice_rad₂_ur h Y, hxy]

@[simp]
lemma det_rad₂ : det (rad₂ a b h X) = 1 :=
  (s).det_of_mem_unipotent (rad₂_mem_unipotent h X)

lemma block₂_mul_rad₂ (d : MGL a R × MGL b R) :
    block₂ a b h d * rad₂ a b h X =
      rad₂ a b h (d.1.val * X * d.2⁻¹.val) * block₂ a b h d := by
  apply (s).mgl_ext
  rintro (_|_) (_|_) <;> simp [Blocks.slice_mul, Matrix.mul_assoc]

/-- The two-block radical as an additive matrix group. -/
def radEquiv (a b : ℕ) {n : ℕ} (h : a + b = n) :
    Multiplicative (Matrix (Fin a) (Fin b) R) ≃* (Blocks.bin a b h).unipotent R where
  toFun X := ⟨rad₂ a b h X.toAdd, rad₂_mem_unipotent h X.toAdd⟩
  invFun g := Multiplicative.ofAdd ((Blocks.bin a b h).slice g.1.val false true)
  left_inv _ := congrArg Multiplicative.ofAdd (slice_rad₂_ur ..)
  right_inv g := Subtype.ext (rad₂_slice h g.2)
  map_mul' _ _ := Subtype.ext (rad₂_add ..)

@[simp]
lemma coe_radEquiv (A : Multiplicative (Matrix (Fin a) (Fin b) R)) :
    (radEquiv a b h A).1 = rad₂ a b h A.toAdd := rfl

lemma radEquiv_symm (g : (s).unipotent R) :
    (radEquiv a b h).symm g = Multiplicative.ofAdd ((s).slice g.1.val false true) := rfl

end OAI.NumberTheory.Langlands.MGL
