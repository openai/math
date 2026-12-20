module

public import OAI.NumberTheory.RankCircuits.Glaze.Ruler

/-!
# Grid quantization

We use half-open square bins, indexed by their lower endpoints. Refinements
are exact, and bins transform equivariantly under translations by whole bins.
`edge` is a small exceptional set outside which perturbation doesn't change bin.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Photon

open OAI.NumberTheory.RankCircuits EC

variable {m d D : ℕ} [NeZero m] [NeZero d] [NeZero D]

def head (_h : m ∣ d) (x : ZMod d) : ZMod m :=
  ((x.val / (d/m) : ℕ) : ZMod m)

theorem head_val (h : m ∣ d) (x : ZMod d) :
    (head h x).val = x.val / (d/m) := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  unfold head
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_div_cancel' h]
  exact x.val_lt

omit [NeZero m] [NeZero d] in
theorem head_natCast (h : m ∣ d) (n : ℕ) :
    head h (n : ZMod d) = ((n / (d/m) : ℕ) : ZMod m) := by
  rw [head, ZMod.val_natCast, show n % d = n % (m * (d/m)) by rw [Nat.mul_div_cancel' h],
    Nat.mod_mul_left_div_self, ZMod.natCast_mod]

theorem head_head (h : m ∣ d) (g : d ∣ D) (x : ZMod D) :
    head h (head g x) = head (h.trans g) x := by
  have e : D/d * (d/m) = D/m := by
    rw [← mul_left_inj' (NeZero.ne m), mul_assoc, Nat.div_mul_cancel h, Nat.div_mul_cancel g,
      Nat.div_mul_cancel (h.trans g)]
  rw [head, head_val, Nat.div_div_eq_div_mul, e]; rfl

def incZ (_h : m ∣ d) (x : ZMod m) : ZMod d := ((d/m*x.val : ℕ) : ZMod d)

theorem head_add (h : m ∣ d) (x : ZMod d) (y : ZMod m) :
    head h (x + incZ h y) = head h x + y := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  rw [← ZMod.natCast_zmod_val x, incZ, ← Nat.cast_add, head_natCast, head_natCast,
    Nat.add_mul_div_left _ _ hp, Nat.cast_add, ZMod.natCast_zmod_val]

theorem incZ_circle (h : m ∣ d) (x : ZMod m) :
    ZMod.toAddCircle (incZ h x) = ZMod.toAddCircle x := by
  rw [incZ, ZMod.toAddCircle_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ZMod.toAddCircle_natCast]
  have e : ((d/m : ℕ) : ℝ) * m = d := by exact_mod_cast Nat.div_mul_cancel h
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  congr 1
  rw [Nat.cast_mul, div_eq_div_iff hd hm, mul_right_comm, e, mul_comm]

theorem coord_inc (h : m ∣ d) (x : Grid m) :
    Grid.ofPair.symm (Grid.inc h x) =
      (incZ h (Grid.ofPair.symm x).1, incZ h (Grid.ofPair.symm x).2) := by
  obtain ⟨p, rfl⟩ := Grid.ofPair.surjective x
  rw [Grid.ofPair.symm_apply_apply, AddEquiv.symm_apply_eq]
  apply Subtype.ext
  apply Pt.coord.injective
  simp [Grid.ofPair, Grid.coord_pair, incZ_circle]

def snap (h : m ∣ d) (x : Grid d) : Grid m :=
  Grid.ofPair (head h (Grid.ofPair.symm x).1, head h (Grid.ofPair.symm x).2)

@[simp] lemma snap_zero (h : m ∣ d) : snap h 0 = 0 := by
  simp [snap, head, ← Prod.mk_zero_zero]

lemma snap_add (h : m ∣ d) (x : Grid d) (y : Grid m) :
    snap h (x + Grid.inc h y) = snap h x + y := by
  apply Grid.ofPair.symm.injective
  ext <;> simp [snap, coord_inc, head_add]

@[simp] lemma snap_inc (h : m ∣ d) (y : Grid m) : snap h (Grid.inc h y) = y := by
  simpa using snap_add h 0 y

@[simp] lemma snap_self (x : Grid m) : snap (dvd_refl m) x = x :=
  snap_inc (dvd_refl m) x

lemma snap_snap (h : m ∣ d) (g : d ∣ D) (x : Grid D) :
    snap h (snap g x) = snap (h.trans g) x := by simp [snap, head_head]

lemma snap_eq (h : m ∣ d) (x y : Grid d) :
    snap h x = snap h y ↔
      (Grid.ofPair.symm x).1.val / (d/m) = (Grid.ofPair.symm y).1.val / (d/m) ∧
      (Grid.ofPair.symm x).2.val / (d/m) = (Grid.ofPair.symm y).2.val / (d/m) := by
  simp only [snap, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  simp only [← head_val h, (ZMod.val_injective m).eq_iff]

lemma snap_close {h : m ∣ d} {x y : Grid d} (he : snap h x = snap h y) :
    dist (x : Pt) (y : Pt) ≤ 1 / m := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  obtain ⟨e₁,e₂⟩ := (snap_eq ..).mp he
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [← mul_le_mul_iff_right₀ hd, mul_one_div, ← Nat.cast_div h
    (by exact_mod_cast NeZero.ne m), Glaze.close_iff]
  exact ⟨Glaze.span_div hp e₁.symm, Glaze.span_div hp e₂.symm⟩

lemma snap_dist (h : m ∣ d) (x : Grid d) :
    dist (x : Pt) (snap h x) ≤ 1 / m := by
  rw [← Grid.coe_inc h]
  exact snap_close (snap_inc h (snap h x)).symm

open Finset Classical

def edge (_h : m ∣ d) (r : ℝ) : Finset (Grid d) :=
  let s := Glaze.strip d (d/m) ⌈d*r⌉₊
  ((s ×ˢ univ) ∪ (univ ×ˢ s)).map Grid.ofPair.toEquiv.toEmbedding

lemma agree_off_edge (h : m ∣ d) (x y : Grid d) (r : ℝ) (hx : x ∉ edge h r)
    (hxy : dist (x : Pt) (y : Pt) ≤ r) : snap h x = snap h y := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hxy' : d * dist (y : Pt) (x : Pt) ≤ (⌈d*r⌉₊ : ℝ) := by
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans (Nat.le_ceil _)
  obtain ⟨h₁,h₂⟩ := (Glaze.close_iff ..).mp hxy'
  obtain ⟨p,rfl⟩ := Grid.ofPair.surjective x
  simp [edge] at hx
  rw [snap_eq, Grid.ofPair.symm_apply_apply]
  rw [Grid.ofPair.symm_apply_apply] at h₁ h₂
  exact ⟨(Glaze.peel hp hx.1 h₁).symm, (Glaze.peel hp hx.2 h₂).symm⟩
lemma edge_card (h : m ∣ d) (r : ℝ) (hr : 0 ≤ r) :
    ((edge h r).card : ℝ) ≤ Nat.card (Grid d) * (18 * m * (r + 1/d)) := by
  have hp : 0 < d/m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)
  have hs := Glaze.strip_count (m := d) (d/m) ⌈d*r⌉₊
  rw [show d / (d/m) = m from Nat.div_eq_of_eq_mul_right hp (Nat.div_mul_cancel h).symm] at hs
  have he : (edge h r).card ≤ 2*d*((m+2)*(2*⌈d*r⌉₊ + 1)) := by
    rw [edge, card_map]
    refine (card_union_le ..).trans ?_
    rw [card_product, card_product, card_univ, ZMod.card]
    nlinarith only [Nat.mul_le_mul_left d hs]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  rw [Nat.card_eq_fintype_card, Grid.card, Nat.cast_pow]
  calc
    _ ≤ 2*d*((m+2)*(2*(⌈d*r⌉₊ : ℝ) + 1)) := by exact_mod_cast he
    _ ≤ 2*d*(3*m*(3*(d*r+1))) := by
      gcongr
      · linarith
      · linarith [mul_nonneg hd.le hr, Nat.ceil_lt_add_one (show 0 ≤ (d : ℝ)*r by positivity)]
    _ = _ := by field_simp; ring

lemma agree_via_snap (h : m ∣ d) (g : d ∣ D) (x y : Grid D) (r : ℝ)
    (hx : snap g x ∉ edge h (r + 2/d)) (hxy : dist (x : Pt) (y : Pt) ≤ r) :
    snap (h.trans g) x = snap (h.trans g) y := by
  rw [← snap_snap h g x, ← snap_snap h g y]
  apply agree_off_edge _ _ _ _ hx
  apply (dist_triangle4 _ (x : Pt) (y : Pt) _).trans
  rw [dist_comm _ (x : Pt)]
  rw [show r + 2/(d:ℝ) = 1/d + r + 1/d by ring]
  exact add_le_add (add_le_add (snap_dist g x) hxy) (snap_dist g y)

end OAI.NumberTheory.ShaFiniteness.Photon
