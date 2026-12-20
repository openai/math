module

public import OAI.NumberTheory.ShaFiniteness.Arch.Snap
public import OAI.NumberTheory.ShaAV.SF.Grid

/- Modified from ShaFiniteness.Arch.Snap; see also credits in ShaFiniteness. -/

/-!
# Grid quantization

We use half-open cubical bins, indexed by their lower endpoints. Refinements
are exact, and bins transform equivariantly under translations by whole bins.
`edgeV` is a small exceptional set outside which perturbation doesn't change bin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits

variable {dim m d D : ℕ} [NeZero m] [NeZero d] [NeZero D]

theorem coord_incV (h : m ∣ d) (x : GridV dim m) :
    GridV.ofCoord.symm (GridV.inc h x) =
      fun i => incZ h (GridV.ofCoord.symm x i) := by
  obtain ⟨p, rfl⟩ := GridV.ofCoord.surjective x
  rw [GridV.ofCoord.symm_apply_apply, AddEquiv.symm_apply_eq]
  apply Subtype.ext
  funext i
  simp [incZ_circle]

def snapV (h : m ∣ d) (x : GridV dim d) : GridV dim m :=
  GridV.ofCoord (fun i => head h (GridV.ofCoord.symm x i))

@[simp] lemma snap_zeroV (h : m ∣ d) : snapV (dim := dim) h 0 = 0 := by
  simp [snapV, head, funext_iff]

lemma snap_addV (h : m ∣ d) (x : GridV dim d) (y : GridV dim m) :
    snapV h (x + GridV.inc h y) = snapV h x + y := by
  apply GridV.ofCoord.symm.injective
  funext i
  simp [snapV, coord_incV, head_add]

@[simp] lemma snap_incV (h : m ∣ d) (y : GridV dim m) : snapV h (GridV.inc h y) = y := by
  simpa using snap_addV h 0 y

@[simp] lemma snap_selfV (x : GridV dim m) : snapV (dvd_refl m) x = x :=
  snap_incV (dvd_refl m) x

lemma snap_snapV (h : m ∣ d) (g : d ∣ D) (x : GridV dim D) :
    snapV h (snapV g x) = snapV (h.trans g) x := by simp [snapV, head_head]

lemma snap_eqV (h : m ∣ d) (x y : GridV dim d) :
    snapV h x = snapV h y ↔
      ∀ i, (GridV.ofCoord.symm x i).val / (d/m) = (GridV.ofCoord.symm y i).val / (d/m) := by
  simp only [snapV, EmbeddingLike.apply_eq_iff_eq, funext_iff]
  simp only [← head_val h, (ZMod.val_injective m).eq_iff]

-- As in RankCircuits.Glaze.Ruler.
private lemma norm_circleV (z : ZMod d) :
    ‖ZMod.toAddCircle z‖ = (z.valMinAbs.natAbs : ℝ) / d := by
  have h : z.valMinAbs.natAbs * 2 ≤ d :=
    (Nat.le_div_iff_mul_le (by decide)).mp (ZMod.natAbs_valMinAbs_le z)
  have h' : |(z.valMinAbs:ℝ)| * 2 ≤ d := by
    simpa using Nat.cast_le (α := ℝ) |>.mpr h
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  conv_lhs => rw [← ZMod.coe_valMinAbs z, ZMod.toAddCircle_intCast]
  rw [(AddCircle.norm_coe_eq_abs_iff _ (by norm_num)).mpr ?_]
  · simp [abs_div, abs_of_pos hd]
  · rw [abs_div, abs_of_pos hd, abs_one, div_le_div_iff₀ hd (by norm_num), one_mul]
    exact h'

lemma close_iffV (x y : GridV dim d) (r : ℕ) :
    d * dist (x : Xtor dim) (y : Xtor dim) ≤ (r:ℝ) ↔
      ∀ i, (GridV.ofCoord.symm x i - GridV.ofCoord.symm y i).valMinAbs.natAbs ≤ r := by
  obtain ⟨p,rfl⟩ := GridV.ofCoord.surjective x
  obtain ⟨q,rfl⟩ := GridV.ofCoord.surjective y
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [mul_comm, ← le_div_iff₀ hd, dist_pi_le_iff (by positivity)]
  simp only [GridV.coord_val, AddEquiv.symm_apply_apply, dist_eq_norm, ← map_sub,
    norm_circleV, div_le_div_iff_of_pos_right hd, Nat.cast_le]

lemma snap_closeV {h : m ∣ d} {x y : GridV dim d} (he : snapV h x = snapV h y) :
    dist (x : Xtor dim) (y : Xtor dim) ≤ 1 / m := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have e := (snap_eqV ..).mp he
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [← mul_le_mul_iff_right₀ hd, mul_one_div, ← Nat.cast_div h
    (by exact_mod_cast NeZero.ne m), close_iffV]
  exact fun i => Glaze.span_div hp (e i).symm

lemma snap_distV (h : m ∣ d) (x : GridV dim d) :
    dist (x : Xtor dim) (snapV h x) ≤ 1 / m := by
  rw [← GridV.coe_inc h]
  exact snap_closeV (snap_incV h (snapV h x)).symm

open Finset Classical

def slabV (s : Finset (ZMod d)) (i : Fin (2*dim)) :=
  Fintype.piFinset fun j => if i = j then s else univ

lemma card_slabV (s : Finset (ZMod d)) (i : Fin (2*dim)) :
    d * (slabV s i).card = d ^ (2*dim) * s.card := by
  rw [slabV, Fintype.card_piFinset]
  have eqn (x : ℕ) : (∏ j, (if i = j then x else 1)) = x := by
    simp
  conv_lhs => lhs; rw [← eqn d]
  conv_rhs =>
    rhs; rw [← eqn s.card]
  rw [show d ^ (2*dim) = ∏ _ : Fin (2*dim), d by simp,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h, ZMod.card]

def edgeV (_h : m ∣ d) (r : ℝ) : Finset (GridV dim d) :=
  let s := Glaze.strip d (d/m) ⌈d*r⌉₊
  (univ.biUnion (slabV s)).map GridV.ofCoord.toEquiv.toEmbedding

lemma agree_off_edgeV (h : m ∣ d) (x y : GridV dim d) (r : ℝ) (hx : x ∉ edgeV h r)
    (hxy : dist (x : Xtor dim) (y : Xtor dim) ≤ r) : snapV h x = snapV h y := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hxy' : d * dist (y : Xtor dim) (x : Xtor dim) ≤ (⌈d*r⌉₊ : ℝ) := by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans (Nat.le_ceil _)
  rw [close_iffV] at hxy'
  rw [snap_eqV]
  intro i
  refine (Glaze.peel hp ?_ (hxy' i)).symm
  intro hi
  apply hx
  unfold edgeV
  refine mem_map.mpr ⟨GridV.ofCoord.symm x, ?_, GridV.ofCoord.apply_symm_apply x⟩
  refine mem_biUnion.mpr ⟨i, mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
  intro j
  by_cases e : i = j
  · subst j; simpa
  · simp [e]

lemma edge_cardV (h : m ∣ d) (r : ℝ) (hr : 0 ≤ r) :
    ((edgeV (dim := dim) h r).card : ℝ) ≤
      Nat.card (GridV dim d) * (18 * dim * m * (r + 1/d)) := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hs := Glaze.strip_count (m := d) (d/m) ⌈d*r⌉₊
  rw [show d / (d/m) = m from Nat.div_eq_of_eq_mul_right hp (Nat.div_mul_cancel h).symm] at hs
  have he : d * (edgeV (dim := dim) h r).card ≤
      (2*dim) * (d^(2*dim) * ((m+2)*(2*⌈d*r⌉₊ + 1))) := by
    rw [edgeV, card_map]
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simp_rw [card_slabV]
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    gcongr
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [Nat.card_eq_fintype_card, GridV.card, Nat.cast_pow]
  rw [← mul_le_mul_iff_right₀ hd]
  calc
    _ ≤ (2*dim:ℝ) * ((d:ℝ)^(2*dim) * ((m+2)*(2*(⌈d*r⌉₊ : ℝ) + 1))) := by exact_mod_cast he
    _ ≤ (2*dim:ℝ) * ((d:ℝ)^(2*dim) * (3*m*(3*(d*r+1)))) := by
      gcongr
      · linarith
      · linarith [mul_nonneg hd.le hr, Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ)*r by positivity)]
    _ = _ := by field_simp; ring

lemma agree_via_snapV (h : m ∣ d) (g : d ∣ D) (x y : GridV dim D) (r : ℝ)
    (hx : snapV g x ∉ edgeV h (r + 2/d)) (hxy : dist (x : Xtor dim) (y : Xtor dim) ≤ r) :
    snapV (h.trans g) x = snapV (h.trans g) y := by
  rw [← snap_snapV h g x, ← snap_snapV h g y]
  apply agree_off_edgeV _ _ _ _ hx
  apply (dist_triangle4 _ (x : Xtor dim) (y : Xtor dim) _).trans
  rw [dist_comm _ (x : Xtor dim)]
  rw [show r + 2/(d:ℝ) = 1/d + r + 1/d by ring]
  exact add_le_add (add_le_add (snap_distV g x) hxy) (snap_distV g y)

end OAI.NumberTheory.ShaFiniteness.Photon
