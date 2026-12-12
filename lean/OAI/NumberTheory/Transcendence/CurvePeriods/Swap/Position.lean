module

public import OAI.NumberTheory.Transcendence.Shared.AGL.Tile
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks

/-!
# Positions (Sharp swap)

Our position group is the affine group with a common linear part and
many offsets. Its phase translations are pure translations in this
group. We give the block-matrix operations, including the central
displacements and transport to different frames, and extend the tiling
construction to this group.

`Atlas` also provides the packing into coarse blocks and payloads,
the slot density/cardinality bounds and the ideal exchange identity.

Paper 6 §i19, i21 (variant for dual scalar clocks).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map

/-- Affine group with common linear part and offsets indexed by cells. -/
@[ext]
structure Position (d C R : Type*) [Fintype d] [DecidableEq d] [CommRing R] where
  lin : GL d R
  off : Matrix d C R

namespace Position

variable {d C R S : Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]

def equiv : Position d C R ≃ GL d R × Matrix d C R where
  toFun p := (p.lin, p.off)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite C] [Finite R] : Finite (Position d C R) := .of_equiv _ equiv.symm
instance [Finite C] [Finite R] : Fintype (Position d C R) := .ofFinite _

instance : DecidableEq (Position d C R) := Classical.typeDecidableEq _

instance : One (Position d C R) := ⟨⟨1, 0⟩⟩
instance : Mul (Position d C R) := ⟨fun p q => ⟨p.lin * q.lin, p.off + p.lin.val * q.off⟩⟩
instance : Inv (Position d C R) := ⟨fun p => ⟨p.lin⁻¹, -(p.lin⁻¹.val * p.off)⟩⟩

variable (p q : Position d C R)

@[simp] theorem lin_one : (1 : Position d C R).lin = 1 := rfl
@[simp] theorem lin_mul : (p * q).lin = p.lin * q.lin := rfl
@[simp] theorem lin_inv : p⁻¹.lin = p.lin⁻¹ := rfl
@[simp] theorem off_one : (1 : Position d C R).off = 0 := rfl
@[simp] theorem off_mul : (p * q).off = p.off + p.lin.val * q.off := rfl
theorem off_inv : p⁻¹.off = -(p.lin⁻¹.val * p.off) := rfl

instance : Group (Position d C R) where
  mul_assoc p q r := Position.ext (by simp [mul_assoc]) (by
    simp [Matrix.mul_assoc, Matrix.mul_add, add_assoc])
  one_mul p := Position.ext (by simp) (by simp)
  mul_one p := Position.ext (by simp) (by simp)
  inv_mul_cancel p := Position.ext (by simp) (by simp [off_inv])

def map (f : R →+* S) : Position d C R →* Position d C S where
  toFun p := ⟨GeneralLinearGroup.map f p.lin, p.off.map f⟩
  map_one' := Position.ext (by simp) (Matrix.map_zero _ (map_zero _))
  map_mul' p q := Position.ext (by simp) (by
    change (p.off + p.lin.val * q.off).map f = _
    rw [Matrix.map_add _ (map_add f), Matrix.map_mul]
    rfl)

@[simp] theorem lin_map (f : R →+* S) :
    (map f p).lin = GeneralLinearGroup.map f p.lin := rfl
@[simp] theorem off_map (f : R →+* S) :
    (map f p).off = p.off.map f := rfl

abbrev reduce (V : ℕ) : Position d C ℤ →* Position d C (ZMod V) := map (Int.castRingHom _)

/-- Restriction to one cell. -/
def cell (c : C) : Position d C R →* AGL d R where
  toFun p := ⟨p.lin, p.off.col c⟩
  map_one' := rfl
  map_mul' p q := AGL.ext rfl (by
    change _ = p.lin.val *ᵥ q.off.col c + p.off.col c
    rw [add_comm]
    rfl)

@[simp] theorem lin_cell (c : C) : (cell c p).lin = p.lin := rfl
@[simp] theorem offset_cell (c : C) : (cell c p).offset = p.off.col c := rfl

theorem cell_map (f : R →+* S) (c : C) :
    cell c (map f p) = AGL.map f (cell c p) := rfl

theorem cell_ext [Nonempty C] {p q : Position d C R} (h : ∀ c, cell c p = cell c q) :
    p = q :=
  Position.ext (congrArg AGL.lin (h (Classical.ofNonempty)))
    (Matrix.ext fun i c => congrArg (fun g : AGL d R => g.offset i) (h c))

theorem rare_cell {H : ℕ} {P : AGL d R → Prop} (h : Rare H P) (c : C) :
    Rare H (fun p => P (cell c p)) := by
  classical
  let cols : Matrix d C R ≃ (C → d → R) :=
    ⟨Matrix.col, fun f => Matrix.of fun i c => f c i, fun _ => rfl, fun _ => rfl⟩
  let e : (GL d R × (d → R)) ≃ AGL d R :=
    ⟨fun x => ⟨x.1, x.2⟩, fun g => (g.lin, g.offset), fun _ => rfl, fun _ => rfl⟩
  exact ((((h.equiv e).fst _).equiv (Equiv.prodAssoc ..).symm).equiv
    (Equiv.prodCongr (.refl _) (cols.trans (Equiv.piSplitAt c (fun _ => d → R))))).equiv equiv

def linear (C : Type*) : GL d R →* Position d C R where
  toFun g := ⟨g, 0⟩
  map_one' := rfl
  map_mul' g h := Position.ext rfl (by simp)

@[simp] theorem lin_linear (g : GL d R) : (linear C g).lin = g := rfl
@[simp] theorem off_linear (g : GL d R) : (linear C g).off = 0 := rfl

theorem linear_injective : Function.Injective (linear C (d := d) (R := R)) :=
  fun _ _ e => congrArg lin e

theorem map_linear (g : GL d R) (f : R →+* S) :
    map f (linear C g) = linear C (GeneralLinearGroup.map f g) :=
  Position.ext rfl (Matrix.map_zero _ (map_zero _))

/-- A phase translation. -/
def shift (x : Matrix d C R) : Position d C R := ⟨1, x⟩

variable (x y : Matrix d C R)

@[simp] theorem lin_shift : (shift x).lin = 1 := rfl
@[simp] theorem off_shift : (shift x).off = x := rfl

@[simp] theorem shift_zero : shift (0 : Matrix d C R) = 1 := rfl
theorem shift_add : shift (x + y) = shift x * shift y := Position.ext (by simp) (by simp)
theorem shift_neg : shift (-x) = (shift x)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (by simp [← shift_add])).symm

@[simp] theorem off_shift_mul : (shift x * p).off = x + p.off := by simp

theorem cell_shift (c : C) : cell c (shift x) = AGL.shift (x.col c) := rfl
@[simp] theorem map_shift (f : R →+* S) : map f (shift x) = shift (x.map f) :=
  Position.ext (by simp) rfl

theorem conj_shift : p * shift x * p⁻¹ = shift (p.lin.val * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  exact Position.ext (by simp) (by simp [add_comm])

theorem decompose : shift p.off * linear C p.lin = p :=
  Position.ext (by simp) (by simp)

/-! ## Tiling -/

variable {b : d → ℕ} {V : ℕ} [NeZero V] (T : AGL.Tiling b V)

/-- Combining cellwise lifts; the same linear part works in all cells. -/
def tile (a : Position d C (ZMod V)) : Position d C ℤ where
  lin := (T.tile (AGL.linear a.lin)).lin
  off := Matrix.of fun i c => (T.tile (cell c a)).offset i

@[simp] theorem cell_tile (a : Position d C (ZMod V)) (c : C) :
    cell c (tile T a) = T.tile (cell c a) :=
  AGL.ext (T.lin_tile_eq rfl) rfl

theorem tile_upper (a : Position d C (ZMod V)) :
    (tile T a).lin.val.BlockUnitriangular b :=
  AGL.mem_upper.mp (T.tile_mem_upper _)

def Interior (m : d → ℕ) (t : ℕ) (a : Position d C (ZMod V)) : Prop :=
  ∀ c, T.Interior m t (cell c a)

variable {T} {m : d → ℕ} {U H t : ℕ} {a : Position d C (ZMod V)}

theorem Interior.mono (h : Interior T m t a) {t' : ℕ} (ht : t' ≤ t) : Interior T m t' a :=
  fun c => T.interior_mono ht (h c)

theorem rare_not_interior [Fintype C] (hT : T.Adequate U H m) {A : ℕ}
    (hA : A * Fintype.card C ≤ H) :
    Rare A (fun a : Position d C (ZMod V) => ¬ Interior T m H a) :=
  (Rare.exists fun c => rare_cell (hT.rare.weaken hA) c).mono fun _ h => not_forall.mp h

structure Small (b : d → ℕ) (U H : ℕ) (g : Position d C ℤ) : Prop where
  upper : g.lin.val.BlockUnitriangular b
  lin : ∀ i j, (g.lin.val i j).natAbs ≤ H
  off : ∀ i c, (g.off i c).natAbs ≤ U * H

theorem step [Nonempty C] (hT : T.Adequate U H m) {g : Position d C ℤ} (hg : Small b U H g)
    (ha : Interior T m (t + 1) a) :
    tile T (reduce V g * a) = g * tile T a ∧ Interior T m t (reduce V g * a) := by
  have h (c : C) : T.tile (cell c (reduce V g * a)) = cell c g * T.tile (cell c a) ∧
      T.Interior m t (cell c (reduce V g * a)) := by
    rw [map_mul, reduce, cell_map]
    have hc : cell c g ∈ AGL.upper b ℤ := hg.upper
    exact T.step hc (hT.cost_le _ hc hg.lin (fun i => hg.off i c)) (ha c)
  refine ⟨cell_ext fun c => ?_, fun c => (h c).2⟩
  rw [cell_tile, map_mul _ g, cell_tile]
  exact (h c).1

theorem small_shift (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small b U H (shift x) :=
  ⟨blockUnitriangular_one, by intro i j; simp [Matrix.one_apply]; split <;> simp [hH], hx⟩

theorem shift_tile [Nonempty C] (z : Matrix d C (ZMod V))
    (hw : ∀ i c, z i c ≠ 0 → T.w i = V) (a : Position d C (ZMod V)) :
    ∃ y : Matrix d C ℤ, (∀ i c, z i c = 0 → y i c = 0) ∧ (∀ i c, (y i c).natAbs ≤ V) ∧
      tile T (shift z * a) = shift y * tile T a := by
  choose y hs hb he using fun c => T.shift_tile (z.col c) (fun i => hw i c) (cell c a)
  refine ⟨Matrix.of fun i c => y c i, fun i c => hs c i, fun i c => hb c i, cell_ext fun c => ?_⟩
  simp only [cell_tile, map_mul, cell_shift]
  exact he c

end Position

/-! ## Two-block positions

The first block is for outer covectors `η`, the second for the slow
clock covectors `y`. In the representation on `[η, y, s]` (where `s`
is scalar clock variables, one per cell), a position acts by right
multiplication
```
  [η, y] ↦ [η, y] lin,    s ↦ s + [η, y] off.
```
-/

abbrev Panel (d C R : Type*) [Fintype d] [DecidableEq d] [CommRing R] :=
  Position (d ⊕ d) C R

namespace Position

open Groups

variable {d C R S : Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]

/-- A loop step. -/
def yStep (C : Type*) : GL d R →* Panel d C R :=
  (linear C).comp (glSum.comp (.inr _ _))

/-- A column: `y ↦ y + zη`. -/
def column (d C : Type*) [Fintype d] [DecidableEq d] (z : R) : Panel d C R :=
  linear C
    { val := fromBlocks 1 (z • 1) 0 1
      inv := fromBlocks 1 ((-z) • 1) 0 1
      val_inv := by simp [fromBlocks_multiply]
      inv_val := by simp [fromBlocks_multiply] }

/-- A row: `s ↦ s + y x`. -/
def yShift (x : Matrix d C R) : Panel d C R :=
  shift (fromRows 0 x)

/-- A central phase translation: `s ↦ s + η x`. -/
def central (x : Matrix d C R) : Panel d C R :=
  shift (fromRows x 0)

/-- For changes of frame. -/
def frame (C : Type*) : GL d R →* Panel d C R :=
  (linear C).comp (glSum.comp ((MonoidHom.id _).prod (.id _)))

/-- Transporting positions to another frame. -/
def transport (g : GL d R) : Panel d C R ≃* Panel d C R :=
  MulAut.conj (frame C g)

variable (p : Panel d C R) (g h : GL d R) (z : R) (x y : Matrix d C R) (f : R →+* S)

theorem transport_apply : transport g p = frame C g * p * (frame C g)⁻¹ := rfl

@[simp] theorem lin_frame : (frame C g).lin = glSum (g, g) := rfl
@[simp] theorem off_frame : (frame C g).off = 0 := rfl

@[simp] theorem lin_yStep : (yStep C g).lin = glSum (1, g) := rfl
@[simp] theorem off_yStep : (yStep C g).off = 0 := rfl

theorem yStep_injective : Function.Injective (yStep C (d := d) (R := R)) :=
  fun _ _ e => congrArg Prod.snd (glSum_injective (linear_injective e))

@[simp] theorem val_lin_column : (column d C z).lin.val = fromBlocks 1 (z • 1) 0 1 := rfl
@[simp] theorem off_column : (column d C z).off = 0 := rfl
theorem column_neg : column d C (-z) = (column d C z)⁻¹ :=
  Position.ext (Units.ext rfl) (by simp [off_inv])

omit [Fintype d] [DecidableEq d] in
theorem add_fromRows (a b x y : Matrix d C R) :
    fromRows a b + fromRows x y = fromRows (a + x) (b + y) :=
  Matrix.ext (by rintro (_ | _) c <;> rfl)

@[simp] theorem lin_yShift : (yShift x).lin = 1 := rfl
@[simp] theorem off_yShift : (yShift x).off = fromRows 0 x := rfl
@[simp] theorem yShift_zero : yShift (0 : Matrix d C R) = 1 := by simp [yShift]
theorem yShift_add : yShift (x + y) = yShift x * yShift y := by
  simp [yShift, ← shift_add, add_fromRows]

@[simp] theorem lin_central : (central x).lin = 1 := rfl
@[simp] theorem off_central : (central x).off = fromRows x 0 := rfl

theorem shift_both : shift (fromRows x y) = central x * yShift y := by
  simp [central, yShift, ← shift_add, add_fromRows]

theorem yStep_yShift :
    yStep C g * yShift x * (yStep C g)⁻¹ = yShift (g.val * x) := by
  simp [yShift, conj_shift, fromBlocks_mul_fromRows]

theorem column_yShift :
    column d C (1 : R) * yShift x * (column d C (1 : R))⁻¹ = central x * yShift x := by
  rw [← shift_both]
  simp [yShift, conj_shift, fromBlocks_mul_fromRows]

theorem shift_fromRows_eq :
    shift (fromRows x y) =
      column d C (1 : R) * yShift x * column d C (-1 : R) * yShift (y - x) := by
  rw [column_neg, column_yShift, mul_assoc, ← yShift_add, add_sub_cancel, shift_both]

@[simp] theorem map_frame :
    map f (frame C g) = frame C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_yStep :
    map f (yStep C g) = yStep C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_column : map f (column d C z) = column d C (f z) :=
  Position.ext (Units.ext (by
    ext i j; cases i <;> cases j <;> simp [Matrix.one_apply, apply_ite f])) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_yShift : map f (yShift x) = yShift (x.map f) := by
  simp [yShift, fromRows_map, Matrix.map_zero _ (map_zero _)]

@[simp] theorem map_central : map f (central x) = central (x.map f) := by
  simp [central, fromRows_map, Matrix.map_zero _ (map_zero _)]

@[simp] theorem map_transport :
    map f (transport g p) = transport (GeneralLinearGroup.map f g) (map f p) := by
  simp [transport_apply]

@[simp] theorem transport_one : transport 1 p = p := by simp [transport_apply]

theorem lin_transport :
    (transport g p).lin = glSum (g, g) * p.lin * (glSum (g, g))⁻¹ := by simp [transport_apply]

@[simp] theorem transport_yStep :
    transport g (yStep C h) = yStep C (g * h * g⁻¹) := by
  rw [transport_apply, mul_inv_eq_iff_eq_mul]
  exact Position.ext (by simp [← map_mul]) (by simp [off_inv])

@[simp] theorem transport_column : transport g (column d C z) = column d C z := by
  rw [transport_apply, mul_inv_eq_iff_eq_mul]
  exact Position.ext (Units.ext (by simp [fromBlocks_multiply])) (by simp)

@[simp] theorem transport_yShift :
    transport g (yShift x) = yShift (g.val * x) := by
  simp [transport_apply, yShift, conj_shift, fromBlocks_mul_fromRows]

@[simp] theorem transport_central :
    transport g (central x) = central (g.val * x) := by
  simp [transport_apply, central, conj_shift, fromBlocks_mul_fromRows]

/-- Positions suitable as gauges (lightly constrained part of
unitriangularity actually used for action on the clocks). -/
structure Admissible (p : Panel d C R) : Prop where
  one : p.lin.val.toBlocks₁₁ = 1
  zero : p.lin.val.toBlocks₂₁ = 0

namespace Admissible

variable {p} {q : Panel d C R}

theorem mul (hp : p.Admissible) (hq : q.Admissible) : (p * q).Admissible :=
  ⟨by simp [toBlocks₁₁_mul, hp.one, hq.one, hq.zero],
   toBlocks₂₁_mul_zero hp.zero hq.zero⟩

theorem inv (hp : p.Admissible) : p⁻¹.Admissible := by
  refine ⟨?_, toBlocks₂₁_units_inv hp.zero⟩
  have h := congrArg toBlocks₁₁ p.lin.inv_mul
  simpa only [toBlocks₁₁_mul_upper hp.zero, hp.one, Matrix.mul_one, toBlocks₁₁_one] using! h

protected theorem map (hp : p.Admissible) (f : R →+* S) : (map f p).Admissible := by
  constructor
  · change p.lin.val.toBlocks₁₁.map f = 1
    rw [hp.one, Matrix.map_one _ (map_zero _) (map_one _)]
  · change p.lin.val.toBlocks₂₁.map f = 0
    rw [hp.zero, Matrix.map_zero _ (map_zero _)]

protected theorem transport (hp : p.Admissible) (g : GL d R) :
    (transport g p).Admissible := by
  constructor <;> rw [lin_transport, Units.val_mul, glSum_inv_val] <;>
    simp [toBlocks₁₁_mul, toBlocks₂₁_mul, hp.one, hp.zero]

theorem lin_eq (hp : p.Admissible) :
    p.lin.val = fromBlocks 1 p.lin.val.toBlocks₁₂ 0 p.lin.val.toBlocks₂₂ := by
  rw [← hp.one, ← hp.zero, fromBlocks_toBlocks]

theorem central_comm (hp : p.Admissible) (x : Matrix d C R) :
    p * central x = central x * p := by
  rw [← mul_inv_eq_iff_eq_mul, central, conj_shift, hp.lin_eq]
  simp [fromBlocks_mul_fromRows]

end Admissible

theorem admissible_one : Admissible (1 : Panel d C R) := ⟨toBlocks₁₁_one, toBlocks₂₁_one⟩
theorem admissible_yStep : Admissible (yStep C g) := ⟨rfl, rfl⟩
theorem admissible_column : Admissible (column d C z) := ⟨rfl, rfl⟩
theorem admissible_shift (x : Matrix (d ⊕ d) C R) : Admissible (shift x) :=
  ⟨toBlocks₁₁_one, toBlocks₂₁_one⟩

def tier (b : d → ℕ) : d ⊕ d → ℕ :=
  Sum.elim (fun _ => 0) fun i => b i + 1

variable {b : d → ℕ} {V : ℕ} [NeZero V]

theorem admissible_upper (hp : p.lin.val.BlockUnitriangular (tier b)) : p.Admissible := by
  constructor
  · rw [← toBlocks₁₁_one (n := d)]
    exact Matrix.ext fun _ _ => hp (Nat.not_lt_zero _)
  · rw [← toBlocks₂₁_one]
    exact Matrix.ext fun _ _ => hp (Nat.not_lt_zero _)

theorem admissible_tile (T : AGL.Tiling (tier b) V) (a : Panel d C (ZMod V)) :
    (tile T a).Admissible :=
  admissible_upper _ (tile_upper T a)

variable {U H : ℕ}

theorem small_yStep (hH : 1 ≤ H) {g : GL d ℤ} (ht : g.val.BlockUnitriangular b)
    (hg : ∀ i j, (g.val i j).natAbs ≤ H) :
    Small (tier b) U H (yStep C g) := by
  constructor
  · exact blockUnitriangular_one.fromBlocks (ht.mono fun _ _ hij => Nat.succ_lt_succ hij)
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply, hg]
    split <;> simp [hH]
  · simp

theorem small_column (hH : 1 ≤ H) {z : ℤ} (hz : z.natAbs ≤ H) :
    Small (tier b) U H (column d C z) := by
  constructor
  · rintro (_ | _) (_ | _) hij <;> simp [Matrix.one_apply]
    simp [tier] at hij
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply, Matrix.intCast_apply] <;> split <;> simp [hz, hH]
  · simp

theorem small_yShift (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small (tier b) U H (yShift x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])

theorem small_central (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small (tier b) U H (central x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])

theorem central_tile [Nonempty C] (T : AGL.Tiling (tier b) V)
    (hw : ∀ i, T.w (.inl i) = V) (z : Matrix d C (ZMod V)) (a : Panel d C (ZMod V)) :
    ∃ y : Matrix d C ℤ, (∀ i c, (y i c).natAbs ≤ V) ∧
      tile T (central z * a) = central y * tile T a := by
  obtain ⟨y, hy, hb, he⟩ := shift_tile (T := T) (fromRows z 0) (by
    rintro (_ | _) c <;> simp [hw]) a
  refine ⟨y.toRows₁, fun i c => hb (.inl i) c, ?_⟩
  have he' : y.toRows₂ = 0 := Matrix.ext fun i c => hy (.inr i) c rfl
  simpa only [central, ← he', fromRows_toRows] using he

end Position

/-! ## Packing positions

Here we generalize over the block type `d` again. We pack a `d × C`
payload matrix over `ZMod U` in the offset: simply read it by reduction,
and let the remainder be the coarse part. A good coarse part is one that
allows at least one payload very interior. Then *all* payloads on that
coarse part are interior, since we can change between them by short moves. -/

open Position

abbrev Payload (d C : Type*) (U : ℕ) := Matrix d C (ZMod U)

variable {d C : Type*} {U V H : ℕ}

/-- Displacement attached to a payload (standard representatives). -/
def payloadVal (j : Payload d C U) : Matrix d C ℤ :=
  j.map fun x => (x.val : ℤ)

theorem map_payloadVal [NeZero U] (j : Payload d C U) :
    (payloadVal j).map (Int.castRingHom (ZMod U)) = j := by
  ext; simp [payloadVal]

theorem payloadVal_mem [NeZero U] (j : Payload d C U) (i : d) (c : C) :
    0 ≤ payloadVal j i c ∧ payloadVal j i c < U :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (j i c).val_lt⟩

variable [Fintype d] [DecidableEq d] [Fintype C]

open Fintype (card)

theorem card_payload [DecidableEq C] [NeZero U] :
    card (Payload d C U) = U ^ (card d * card C) := by
  rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    ← pow_mul, mul_comm]

theorem Position.card_le [NeZero V] :
    card (Position d C (ZMod V)) ≤ V ^ (card d * card d) * V ^ (card d * card C) := by
  classical
  rw [Fintype.card_congr Position.equiv, Fintype.card_prod, ← card_payload, ← card_payload]
  exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Units.val_injective)

/-- Packed layout based on tiling. -/
structure Atlas (b : d → ℕ) (C : Type*) [Fintype C] (U V H : ℕ) [NeZero V] where
  dvd : U ∣ V
  two_le : 2 ≤ H
  many : 2 * card C ≤ H
  tiling : AGL.Tiling b V
  margin : d → ℕ
  adequate : tiling.Adequate U H margin
  full (i) : b i = 0 → tiling.w i = V

variable {b : d → ℕ} [NeZero U] [NeZero V]

namespace Atlas

variable (A : Atlas b C U V H)

omit [NeZero U] in
theorem exists_atlas (b : d → ℕ) (C : Type*) [Fintype C] [Nonempty C] {B e : ℕ}
    (hB : 2 ≤ B) (hc : 2 * card C ≤ B ^ e)
    (hV : U * B ^ AGL.Tiling.exponent (card d) e ∣ V) :
    Nonempty (Atlas b C U V (B ^ e)) := by
  let M := B ^ AGL.Tiling.exponent (card d) e
  have hp : (V / M) * M = V := Nat.div_mul_cancel ((dvd_mul_left ..).trans hV)
  obtain ⟨T, m, hT, _, hw⟩ :=
    AGL.Tiling.exists_adequate b e (V/M) hB (V := V) (dvd_of_eq hp)
  have hU : U ≤ V / M := Nat.le_div_iff_mul_le (by unfold M; exact Nat.pow_pos (by omega)) |>.mpr
    (Nat.le_of_dvd (NeZero.pos V) hV)
  exact ⟨{
    dvd := (dvd_mul_right ..).trans hV
    two_le := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hc
    many := hc
    tiling := T
    margin := m
    adequate := ⟨hT.rare, fun g h h' ho => hT.cost_le g h h' (fun i =>
      (ho i).trans (Nat.mul_le_mul_right _ hU))⟩
    full := fun i hi => (hw i (by simp [hi])).trans hp
  }⟩

def read (a : Position d C (ZMod V)) : Payload d C U :=
  a.off.map (ZMod.castHom A.dvd (ZMod U))

abbrev Good := Interior A.tiling A.margin (C := C)

def Coarse :=
  {a : Position d C (ZMod V) //
      A.read a = 0 ∧ ∃ j : Payload d C U, A.Good H (reduce V (shift (payloadVal j)) * a)}

instance : Finite A.Coarse := by unfold Coarse; infer_instance
instance : Fintype A.Coarse := .ofFinite _
instance : DecidableEq A.Coarse := Classical.typeDecidableEq _

/-- Packed position. -/
def pack (c : A.Coarse) (j : Payload d C U) : Position d C (ZMod V) :=
  reduce V (shift (payloadVal j)) * c.val

omit [NeZero U] in
theorem read_move (x : Matrix d C ℤ) (a : Position d C (ZMod V)) :
    A.read (reduce V (shift x) * a) = x.map (Int.castRingHom _) + A.read a := by
  ext
  simp only [reduce, map_shift, read, off_shift_mul, Matrix.map_apply, Matrix.add_apply,
    map_add, Int.coe_castRingHom, map_intCast]

theorem read_shift (j : Payload d C U) (a : Position d C (ZMod V)) :
    A.read (reduce V (shift (payloadVal j)) * a) = j + A.read a := by
  rw [A.read_move, map_payloadVal]

@[simp] theorem read_pack (c : A.Coarse) (j : Payload d C U) :
    A.read (A.pack c j) = j := by
  rw [pack, A.read_shift, c.property.1, add_zero]

omit [NeZero U] in
theorem move_pack (c : A.Coarse) {i j : Payload d C U} {x : Matrix d C ℤ}
    (hx : x + payloadVal i = payloadVal j) :
    reduce V (shift x) * A.pack c i = A.pack c j := by
  rw [pack, pack, ← hx, shift_add, map_mul, mul_assoc]

theorem pack_injective : Function.Injective2 A.pack := by
  intro c c' j j' h
  have e : j = j' := by simpa using congrArg A.read h
  subst j'
  exact ⟨Subtype.ext (mul_left_cancel h), rfl⟩

/-- Can change arbitrarily inside a block without losing interiority too badly. -/
theorem pack_good [Nonempty C] (c : A.Coarse) (j : Payload d C U) {t : ℕ} (ht : t < H) :
    A.Good t (A.pack c j) := by
  obtain ⟨i, hi⟩ := c.property.2
  let x := payloadVal j - payloadVal i
  have hm : Small b U H (shift x) := by
    have hH : 1 ≤ H := le_trans (by decide) A.two_le
    refine small_shift hH (fun r c => le_trans ?_ (Nat.le_mul_of_pos_right U hH))
    have := payloadVal_mem i r c
    have := payloadVal_mem j r c
    dsimp [x]; omega
  rw [← A.move_pack c (show x + payloadVal i = payloadVal j from sub_add_cancel ..)]
  exact (step A.adequate hm (hi.mono ht)).2

theorem exists_pack {a : Position d C (ZMod V)} (ha : A.Good H a) :
    ∃ c, A.pack c (A.read a) = a := by
  let q := reduce V (shift (payloadVal (A.read a)))
  have he : reduce V (shift (payloadVal (A.read a))) * (q⁻¹ * a) = a := mul_inv_cancel_left q a
  refine ⟨⟨q⁻¹ * a, ?_, A.read a, he.symm ▸ ha⟩, he⟩
  have := congrArg A.read he
  rwa [A.read_shift, add_eq_left] at this

omit [NeZero U] in
theorem rare_not_good {M : ℕ} (h : M * card C ≤ H) :
    Rare M (fun a => ¬ A.Good H a) :=
  rare_not_interior A.adequate h

theorem dense [DecidableEq C] :
    card (Position d C (ZMod V)) ≤ 2 * (card A.Coarse * card (Payload d C U)) := by
  classical
  have h := A.rare_not_good A.many
  rw [Rare, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (A.Good H)] at h
  have hs : card {a // A.Good H a} ≤ card A.Coarse * card (Payload d C U) := by
    rw [← Fintype.card_prod]
    choose e he using fun a : {a // A.Good H a} => A.exists_pack a.property
    refine Fintype.card_le_of_injective (fun a => (e a, A.read a.val)) (fun a b hab =>
      Subtype.ext ?_)
    simpa only [he] using congrArg (fun x => A.pack x.1 x.2) hab
  omega

instance : Nonempty A.Coarse := by
  classical
  exact Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le A.dense)))

theorem coarse_le :
    card A.Coarse ≤ V ^ (card d * card d) * (V / U) ^ (card d * card C) := by
  classical
  rw [← Nat.mul_le_mul_right_iff (Fintype.card_pos (α := Payload d C U))]
  conv_rhs => rw [card_payload, mul_assoc, ← mul_pow, Nat.div_mul_cancel A.dvd]
  rw [← Fintype.card_prod]
  exact (Fintype.card_le_of_injective _ A.pack_injective.uncurry).trans Position.card_le


/-! ## Ideal exchange protocol -/

open Equiv

section
variable {X B : Type*}

/-- Multiply by a position depending on a control index. Leaves an additional
buffer index fixed. -/
def control :
    (X → Position d C ℤ) →* Perm (Position d C (ZMod V) × X × B) where
  toFun f :=
    { toFun := fun s => (reduce V (f s.2.1) * s.1, s.2)
      invFun := fun s => ((reduce V (f s.2.1))⁻¹ * s.1, s.2)
      left_inv := by intro; simp
      right_inv := by intro; simp }
  map_one' := Perm.ext fun _ => by simp
  map_mul' := fun _ _ => Perm.ext fun _ => by simp [mul_assoc]

omit [NeZero V] [Fintype C] in
@[simp] theorem control_apply (f : X → Position d C ℤ) (s : Position d C (ZMod V) × X × B) :
    control f s = (reduce V (f s.2.1) * s.1, s.2) := rfl

/-- Carrier update (position unchanged). -/
def update : Perm (Position d C (ZMod V) × Payload d C U × B) :=
  Function.Involutive.toPerm (fun s => (s.1, A.read s.1 - s.2.1, s.2.2)) (by intro; simp)

omit [NeZero U] in
@[simp] theorem update_apply (s : Position d C (ZMod V) × Payload d C U × B) :
    A.update s = (s.1, A.read s.1 - s.2.1, s.2.2) := rfl

/-- Add carrier payload; update carrier; subtract new carrier. -/
def exchange : Perm (Position d C (ZMod V) × Payload d C U × B) :=
  control (fun i => shift (-payloadVal i)) * A.update * control (fun j => shift (payloadVal j))

theorem exchange_pack (c : A.Coarse) (i j : Payload d C U) (x : B) :
    A.exchange (A.pack c i, j, x) = (A.pack c j, i, x) := by
  simp only [exchange, Perm.mul_apply, control_apply, update_apply, read_shift, read_pack,
    add_sub_cancel_left]
  rw [← mul_assoc, ← map_mul, ← shift_add, A.move_pack c (j := j) (by abel)]

end
end Atlas
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
