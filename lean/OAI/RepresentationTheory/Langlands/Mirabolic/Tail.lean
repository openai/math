module

public import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
public import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-!
# Tails in upper unipotents

The tail at a is the subgroup whose upper-left a-corner is identity.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped Matrix

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL


variable {K : Type} [CommRing K] {a b n : ℕ}

def unipP (h : a+b=n) : unip n K →* (Blocks.bin a b h).parabolic K :=
  Subgroup.inclusion (unip_le_borel.trans (Blocks.borel_le_parabolic _))

def corner (h : a ≤ n) : unip n K →* MGL a K :=
  let e := Nat.add_sub_of_le h
  (MonoidHom.fst _ _).comp ((proj₂ _ _ e).comp (unipP e))

def Tail (h : a ≤ n) (u : unip n K) : Prop := corner h u = 1

lemma corner_proj (h : a+b=n) (u : unip n K) :
    corner (by omega : a ≤ n) u = (proj₂ a b h (unipP h u)).1 := by
  obtain rfl : b = n-a := by omega
  rfl

lemma corner_unip (h : a ≤ n) (u : unip n K) : corner h u ∈ unip a K :=
  (Blocks.mem_unip_iff_proj _ (unipP (Nat.add_sub_of_le h) u)).mp u.2 false

lemma corner_apply (h : a ≤ n) (u : unip n K) (i j : Fin a) :
    (corner h u).val i j = u.val.val (i.castLE h) (j.castLE h) := by
  rw [corner_proj (Nat.add_sub_of_le h), val_proj₂_fst, Blocks.slice_apply,
    Blocks.coord_bin_false, Blocks.coord_bin_false]
  rfl

lemma tail_one (h : 1 ≤ n) (u : unip n K) : Tail h u := by
  apply Units.ext
  ext i j
  exact mem_unip.mp (corner_unip h u) (le_of_eq (Subsingleton.elim _ _))

lemma Tail.full {u : unip n K} (h : Tail (le_refl n) u) : u = 1 := by
  apply Subtype.ext
  have : corner (le_refl n) u = u.val := by ext i j; exact corner_apply _ u i j
  exact this.symm.trans h

/-- Embedding of the column subgroup. -/
def colUnip (h : a < n) (x : Fin a → K) : unip n K :=
  ⟨embedUL h (column x), (embedUL_mem_unip ..).mpr (column_mem_unip x)⟩

lemma corner_col (h : a < n) (x : Fin a → K) : corner h (colUnip h x) = column x := by
  ext i j
  rw [corner_apply]
  exact embedUL_apply_castLE ..

lemma simple_col (h : a < n) (x : Fin a → K) :
    simpleSum (colUnip h x).val = eLast a K ⬝ᵥ x :=
  (simpleSum_embedUL ..).trans (simpleSum_column x)

lemma Tail.peel {h : a < n} {u : unip n K} (hu : Tail (Nat.le_of_lt h) u)
    (x : Fin a → K) (hx : lastCol (corner h u) = x) :
    ∃ t, Tail h t ∧ u = colUnip h x * t := by
  let p : mirab (a+1) K := ⟨corner h u, unip_le_mirab (corner_unip h u)⟩
  have e : mirabProj p = 1 := calc
    _ = corner h.le u := by
      ext i j
      rw [mirabProj_apply, corner_apply, corner_apply]
      rfl
    _ = 1 := hu
  have he := mirab_decomp p
  rw [e, map_one, mul_one, show lastCol p.val = x from hx] at he
  refine ⟨_, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [Tail,map_mul,map_inv,corner_col, he]
  exact inv_mul_cancel _

section

variable (h : a+b=n) (X : Matrix (Fin a) (Fin b) K)

def radUnip : unip n K :=
  ⟨rad₂ a b h X, Blocks.unipotent_le_unip _ (rad₂_mem_unipotent h X)⟩

lemma tail_rad : Tail (by omega : a ≤ n) (radUnip h X) := by
  rw [Tail, corner_proj h]
  apply Units.ext
  rw [val_proj₂_fst]
  exact slice_rad₂_ul ..

lemma last_rad (hb : 0 < b) :
    lastCol (corner (by omega : a+1 ≤ n) (radUnip h X)) = fun i => X i ⟨0,hb⟩ := by
  funext i
  rw [lastCol_apply, corner_apply]
  have e := congrFun₂ (slice_rad₂_ur h X) i ⟨0,hb⟩
  rw [Blocks.slice_apply, Blocks.coord_bin_false, Blocks.coord_bin_true] at e
  exact e

def lowUnip (d : unip b K) : unip n K :=
  ⟨block₂ a b h (1,d.val), (block₂_mem_unip ..).mpr ⟨(unip a K).one_mem, d.2⟩⟩

lemma Tail.split {u : unip n K} (hu : Tail (by omega : a ≤ n) u) :
    ∃ Y d, u = radUnip h Y * lowUnip h d := by
  rw [Tail, corner_proj h] at hu
  let d : unip b K := ⟨(proj₂ _ _ h (unipP h u)).2,
    (Blocks.mem_unip_iff_proj ..).mp (show (unipP h u).val ∈ unip n K from u.2) true⟩
  let t := u * (lowUnip h d)⁻¹
  have ht : t.val ∈ (Blocks.bin a b h).unipotent K := by
    apply (mem_bin_unipotent_iff_proj₂ h (unipP h t)).mpr
    have e : proj₂ a b h (unipP h (lowUnip h d)) = (1,d.val) := proj₂_block₂ ..
    unfold t
    rw [map_mul, map_inv, map_mul, map_inv, e, mul_inv_eq_one]
    exact Prod.ext hu rfl
  refine ⟨(Blocks.bin a b h).slice t.val.val false true, d, ?_⟩
  rw [← mul_inv_eq_iff_eq_mul]
  exact Subtype.ext (rad₂_slice h ht).symm

end

/-! ## Inclusions into mirabolic -/

abbrev up : unip n K →* mirab n K :=
  Subgroup.inclusion unip_le_mirab

variable [TopologicalSpace K] [IsTopologicalRing K]

def glP (h : a < n) : MGL a K →ₜ* mirab n K :=
  ⟨(embedUL h.le).codRestrict _ (fun _ => embedUL_mem_mirab _ _ h),
   continuous_induced_rng.mpr (continuous_embedUL _)⟩

def mirP (h : a ≤ n) : mirab a K →ₜ* mirab n K :=
  ⟨((embedUL h).comp (mirab a K).subtype).codRestrict _ (by
      intro p
      change embedUL h p.val ∈ _
      rcases h.eq_or_lt with rfl|hlt
      · rw [embedUL_refl]; exact p.2
      · exact embedUL_mem_mirab _ _ hlt),
   continuous_induced_rng.mpr ((continuous_embedUL h).comp continuous_subtype_val)⟩

lemma mirP_self (p : mirab n K) : mirP (le_refl n) p = p :=
  Subtype.ext (embedUL_refl ..)

lemma mirP_lift (h : a < n) (g : MGL a K) :
    mirP h (mirabLift g) = glP h g :=
  Subtype.ext (embedUL_embedUL (Nat.le_succ a) g h)

def colP (h : a < n) : Multiplicative (Fin a → K) →ₜ* mirab n K :=
  (mirP h).comp ⟨mirabColumn, continuous_mirabColumn⟩

lemma glP_colP (h : a < n) (g : MGL a K) (x : Multiplicative (Fin a → K)) :
    glP h g * colP h x =
      colP h (Multiplicative.ofAdd (g.val *ᵥ x.toAdd)) * glP h g := by
  rw [← mirP_lift]
  have e (y : Multiplicative (Fin a → K)) : colP h y = mirP h (mirabColumn y) := rfl
  rw [e, e, ← map_mul, ← map_mul]
  exact congrArg (mirP h) (Subtype.ext (embedUL_mul_column ..))

end OAI.RepresentationTheory.Langlands.Mirabolic
