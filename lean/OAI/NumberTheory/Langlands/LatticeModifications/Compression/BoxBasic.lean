module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Grids
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Transversal

/-!
# Rectangular boxes

Arithmetic in noise groups, relating box points to rectangular grid quotients.
An axis has spacing σ/depth and period bins·σ. Box formulations work
with vectors and scale σ positive axis by axis.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

namespace Cell

variable (c : Cell) {σ : ℝ}

lemma side_pos (h : 0 < σ) : 0 < c.side σ := by unfold side; positivity
lemma mesh_pos (h : 0 < σ) : 0 < c.mesh σ := by unfold mesh; positivity

lemma side_of_mesh (σ : ℝ) :
    c.side σ = ((c.bins.val * c.depth.val : ℕ) : ℝ) * c.mesh σ := by
  have : (c.depth.val : ℝ) ≠ 0 := by positivity
  rw [side, Nat.cast_mul, mesh, mul_assoc, mul_div_cancel₀ _ this]

lemma blur_tick (σ : ℝ) : σ ∈ ticks (c.mesh σ) := by
  convert nat_mul_tick (c.mesh σ) c.depth.val
  exact (mul_div_cancel₀ σ (by positivity)).symm

lemma side_tick (σ : ℝ) : c.side σ ∈ ticks σ := nat_mul_tick ..

lemma side_le_mesh (σ : ℝ) : ticks (c.side σ) ≤ ticks (c.mesh σ) :=
  (ticks_le (c.side_tick σ)).trans (ticks_le (c.blur_tick σ))

lemma point_mem (σ : ℝ) (x : c.Noise) : c.point σ x ∈ ticks (c.mesh σ) := nat_mul_tick ..

@[simp] lemma point_zero (σ : ℝ) : c.point σ 0 = 0 := by simp [point]

lemma point_Ico (h : 0 < σ) (x : c.Noise) : c.point σ x ∈ Set.Ico 0 (c.side σ) := by
  have hp := c.mesh_pos h
  rw [point, side_of_mesh]
  exact ⟨by positivity, (mul_lt_mul_iff_left₀ hp).mpr (Nat.cast_lt.mpr x.isLt)⟩

lemma point_inj (h : 0 < σ) : Function.Injective (c.point σ) :=
  fun _ _ he => Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ (c.mesh_pos h).ne' he))

lemma point_unique (h : 0 < σ) {x y : c.Noise}
    (he : c.point σ x - c.point σ y ∈ ticks (c.side σ)) : x = y :=
  c.point_inj h (tick_unique he (c.point_Ico h x) (c.point_Ico h y))

lemma point_congr_nat (σ : ℝ) (n : ℕ) :
    n * c.mesh σ - c.point σ (Fin.ofNat _ n) ∈ ticks (c.side σ) := by
  let m := c.bins.val * c.depth.val
  have he : (n:ℝ) = (↑(n%m) : ℝ) + m * (↑(n/m) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n m).symm
  rw [point, Fin.val_ofNat, he, add_mul, add_sub_cancel_left, mul_comm (m : ℝ),
    mul_assoc, ← c.side_of_mesh σ]
  exact nat_mul_tick ..

lemma point_add (σ : ℝ) (x y : c.Noise) :
    Cong (ticks (c.side σ)) (c.point σ (x+y)) (c.point σ x + c.point σ y) := by
  symm
  rw [Cong.iff]
  simpa only [point, Nat.cast_add, add_mul, Fin.val_add, Fin.val_ofNat] using c.point_congr_nat σ (x.val + y.val)


lemma trans_point (h : 0 < σ) :
    Transversal (ticks (c.side σ)) (ticks (c.mesh σ)) (c.point σ) where
  le := c.side_le_mesh σ
  mem := c.point_mem σ
  inj he := c.point_unique h he.mem
  cover a ha := by
    let s := snap (c.side σ) a
    have hs := snap_mem (c.side σ) a
    obtain ⟨n, hn⟩ := mem_ticks.mp ((ticks _).sub_mem ha (c.side_le_mesh _ hs))
    have hn₀ : 0 ≤ n := by
      exact_mod_cast (nonneg_of_mul_nonneg_left
        (hn ▸ (sub_snap (c.side_pos h) a).1 : 0 ≤ (n : ℝ) * _) (c.mesh_pos h))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [Int.cast_natCast] at hn
    refine ⟨Fin.ofNat _ n, (Cong.of_mem (c.point_congr_nat σ n)).symm.trans ?_⟩
    rw [← hn, Cong, map_sub, Cong.cl_zero hs, sub_zero]

def ptr (σ : ℝ) : c.Noise →+ ℝ ⧸ ticks (c.side σ) where
  toFun x := cl _ (c.point σ x)
  map_zero' := by rw [point_zero, map_zero]
  map_add' x y := (c.point_add σ x y).eq.trans (map_add _ _ _)

lemma point_zsmul (σ : ℝ) (j : ℤ) (x : c.Noise) :
    Cong (ticks (c.side σ)) (c.point σ (j • x)) (j • c.point σ x) :=
  (map_zsmul (c.ptr σ) j x).trans (map_zsmul (cl _) _ _).symm


abbrev Bin := Fin c.bins.val
abbrev Depth := Fin c.depth.val

def bin (x : c.Noise) : c.Bin := (c.read x).1
def slot (x : c.Noise) : c.Depth := (c.read x).2

lemma point_split (σ : ℝ) (x : c.Noise) :
    c.point σ x = (c.bin x).val * σ + (c.slot x).val * c.mesh σ := by
  have hx : x.val = (c.slot x).val + c.depth.val * (c.bin x).val :=
    (Nat.mod_add_div x.val c.depth.val).symm
  rw [point, hx]
  push_cast
  rw [add_mul, mul_comm (c.depth.val : ℝ), mul_assoc]
  rw [mesh, mul_div_cancel₀ _ (by positivity : (c.depth.val : ℝ) ≠ 0), add_comm]

lemma snap_point (h : 0 < σ) (x : c.Noise) :
    snap σ (c.point σ x) = (c.bin x).val * σ := by
  refine snap_eq (nat_mul_tick ..) ?_
  rw [point_split, add_sub_cancel_left]
  have hp := c.mesh_pos h
  refine ⟨by positivity, ?_⟩
  exact lt_of_lt_of_eq ((mul_lt_mul_iff_left₀ hp).mpr (Nat.cast_lt.mpr (c.slot x).isLt))
    (mul_div_cancel₀ σ (by positivity))

lemma point_one_div (h : 0 < σ) (x : c.Noise) : c.point σ x / σ = c.point 1 x := by
  unfold point mesh
  field_simp

end Cell

variable {ι : Type}

lemma cong_net {g x y : V ι} :
    Cong (net g) x y ↔ ∀ i, Cong (ticks (g i)) (x i) (y i) := by
  simp only [Cong.iff, mem_net, Pi.sub_apply]

namespace Box

variable (b : Box ι) {σ : V ι}

lemma side_pos (h : Vpos σ) : Vpos (b.side σ) := fun i => (b i).side_pos (h i)
lemma mesh_pos (h : Vpos σ) : Vpos (b.mesh σ) := fun i => (b i).mesh_pos (h i)

lemma blur_mem (σ : V ι) : σ ∈ net (b.mesh σ) := fun _ => Cell.blur_tick ..
lemma side_mem (σ : V ι) : b.side σ ∈ net σ := fun _ => Cell.side_tick ..
lemma side_mem_mesh (σ : V ι) : b.side σ ∈ net (b.mesh σ) :=
  net_le (b.blur_mem _) (b.side_mem _)

lemma point_mem (σ : V ι) (x : b.Noise) : b.point σ x ∈ net (b.mesh σ) :=
  fun _ => Cell.point_mem ..

@[simp] lemma point_zero (σ : V ι) : b.point σ 0 = 0 :=
  funext fun i => (b i).point_zero _

lemma trans_point (h : Vpos σ) :
    Transversal (net (b.side σ)) (net (b.mesh σ)) (b.point σ) where
  le := net_le (b.side_mem_mesh _)
  mem := b.point_mem σ
  inj he := funext fun i => ((b i).trans_point (h i)).inj (cong_net.mp he i)
  cover a ha := by
    choose x hx using fun i => ((b i).trans_point (h i)).cover (a i) (ha i)
    exact ⟨x,cong_net.mpr hx⟩

lemma point_inside (h : Vpos σ) (x : b.Noise) : inside (b.side σ) (b.point σ x) :=
  fun i => (b i).point_Ico (h i) _

lemma point_add (σ : V ι) (x y : b.Noise) :
    Cong (net (b.side σ)) (b.point σ (x+y)) (b.point σ x + b.point σ y) :=
  cong_net.mpr fun _ => Cell.point_add ..

lemma point_zsmul (σ : V ι) (j : ℤ) (x : b.Noise) :
    Cong (net (b.side σ)) (b.point σ (j • x)) (j • b.point σ x) :=
  cong_net.mpr fun _ => Cell.point_zsmul ..

abbrev Bin := (i : ι) → (b i).Bin
abbrev Depth := (i : ι) → (b i).Depth

def bin (x : b.Noise) : b.Bin := fun i => (b i).bin (x i)
def slot (x : b.Noise) : b.Depth := fun i => (b i).slot (x i)

def split : b.Noise ≃ b.Bin × b.Depth where
  toFun x := (b.bin x,b.slot x)
  invFun y i := (b i).read.symm (y.1 i, y.2 i)
  left_inv _ := funext fun i => (b i).read.symm_apply_apply _
  right_inv _ := Prod.ext (funext fun i => congrArg Prod.fst ((b i).read.apply_symm_apply _))
    (funext fun i => congrArg Prod.snd ((b i).read.apply_symm_apply _))

variable [Fintype ι]

lemma card_bin : Nat.card b.Bin = ∏ i, (b i).bins.val := by
  classical
  simp [Bin, Cell.Bin, Nat.card_eq_fintype_card, Fintype.card_pi]

lemma card_depth : Nat.card b.Depth = ∏ i, (b i).depth.val := by
  classical
  simp [Depth, Cell.Depth, Nat.card_eq_fintype_card, Fintype.card_pi]

omit [Fintype ι] in
lemma card_noise : Nat.card b.Noise = Nat.card b.Bin * Nat.card b.Depth :=
  (Nat.card_congr b.split).trans (Nat.card_prod ..)

lemma prod_side (σ : V ι) :
    ∏ i, b.side σ i = Nat.card b.Bin * ∏ i, σ i := by
  simp [side, Cell.side, Finset.prod_mul_distrib, card_bin]

lemma prod_blur (σ : V ι) :
    ∏ i, σ i = Nat.card b.Depth * ∏ i, b.mesh σ i := by
  rw [card_depth, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ (σ i) (by positivity)).symm

end Box
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
