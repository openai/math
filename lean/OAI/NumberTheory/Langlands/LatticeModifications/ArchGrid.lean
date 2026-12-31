module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gears
public import OAI.NumberTheory.Langlands.CubeChart.Cube

/-!
# Real placement

For the real meshes of Paper 4 (`rates:resolutions`), tile one cube by much
smaller cubes of a prescribed side. Two constructions:

* Cover: allows overlap and excursions near the edge.
* Pack: tile points carry a sub-grid for taking samples.

The counts are asymptotically exact. Here everything happens inside a single
small cube. The covering/counting helpers here use absolute coordinates;
the packing for lower bounds uses physical coordinates relative to
tile centers, allowing exteriors of general (vanishing) side.

For the estimates along a microscopic regime see `ArchGrid.ArchGridAsymptotic`.
-/

@[expose] public section
noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

variable (q : Gears) (x : Chip) (m : Micro) (ℓ : ℝ)

/-- Tiny side for basic-coordinate cubes used in local estimates. -/
def spot : ℝ := exp (-(m.lg ^ (7.7 : ℝ)))

/-- Small-side counting band. -/
def Side : Prop := exp (-(m.lg ^ (7.7 : ℝ))) ≤ ℓ ∧ ℓ ≤ exp (-(m.lg ^ 5))

/-- Admissible side lengths for the exterior cube. -/
def Wide : Prop :=
  exp (-(m.lg ^ (7.6 : ℝ))) ≤ ℓ ∧ ℓ ≤ max (exp (-(m.lg ^ 5))) (2*x.side m)

lemma Wide.pos {x : Chip} {m : Micro} {ℓ : ℝ} (h : Wide x m ℓ) : 0 < ℓ :=
  (exp_pos _).trans_le h.1

lemma spot_side : Side m (spot m) := by
  refine ⟨le_rfl,?_⟩
  rw [spot, exp_le_exp, neg_le_neg_iff, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)

/-- The rank multiplier of the big cube. -/
def factor : ℝ := q.density x m * (q.haar * ℓ ^ q.g)

lemma factor_side : factor q x m (x.side m) = q.density x m * q.mu x m := rfl

lemma factor_cost : m.mass * factor q x m (x.side m) = q.cost x m := (mul_assoc ..).symm

lemma Side.pos {m : Micro} {ℓ : ℝ} (h : Side m ℓ) : 0 < ℓ := (exp_pos _).trans_le h.1

lemma factor_pos {ℓ : ℝ} (h : 0 < ℓ) : 0 < factor q x m ℓ := by unfold factor; positivity

/-- Map scale from chart width to score units. -/
def scale : ℝ := m.M * q.scan x m * m.gain

def span : ℝ := m.M ^ (0.30 : ℝ)

def sep : ℝ := m.M ^ (0.28 : ℝ)

lemma scale_pos : 0 < scale q x m := by unfold scale; positivity
lemma span_pos : 0 < span m := by unfold span; positivity
lemma sep_pos : 0 < sep m := by unfold sep; positivity

positivity_by scale _ _ _ using scale_pos
positivity_by span _ using span_pos
positivity_by sep _ using sep_pos

lemma factor_eq :
    factor q x m ℓ = (scale q x m * ℓ / √(2*π))^q.g := by
  rw [factor,Gears.density,scale]
  rw [show ∀ a b : ℝ, q.haar⁻¹ * a * (q.haar * b) = a*b by intros; field_simp]
  rw [← mul_pow]
  congr 1
  ring

def slack : ℝ := √ℓ + m.lg⁻¹

/-- The number of tiles along one axis for lower (packing). -/
def lowN : ℕ := ⌊(ℓ / (span m / scale q x m)) / (1 + 2 * slack m ℓ)⌋₊ + 1

/-- The number for an upper cover. -/
def coverN (K : ℝ) : ℕ := ⌊scale q x m * ℓ / K⌋₊ + 1

/-- Lower samples along one axis within one tile. -/
def count (δ : ℝ) : ℕ := ⌊span m / δ⌋₊ + 1

instance : NeZero (lowN q x m ℓ) := ⟨Nat.succ_ne_zero _⟩
instance (K) : NeZero (coverN q x m ℓ K) := ⟨Nat.succ_ne_zero _⟩
instance (δ) : NeZero (count m δ) := ⟨Nat.succ_ne_zero _⟩

abbrev LowIdx (δ : ℝ) := Fin (count m δ)
abbrev SubGrid (δ : ℝ) := Fin q.g → LowIdx m δ
abbrev LowTile := Fin q.g → Fin (lowN q x m ℓ)
abbrev CoverTile (K : ℝ) := Fin q.g → Fin (coverN q x m ℓ K)
abbrev ListIdx (δ : ℝ) := LowTile q x m ℓ × SubGrid q m δ

def centered {n : ℕ} (i : Fin n) : ℝ := i.val - ((n : ℝ) - 1)/2

section Points

variable {H : Type} {d n : ℕ}

def mid (ℓ : ℝ) (t : Fin d → Fin n) (j : Fin d) : ℝ := centered (t j) * (ℓ / n)

/-- The tile center for either packing or covering. -/
def center (C : CubeChart H d) (ℓ : ℝ) (t : Fin d → Fin n) : H :=
  C.atPt (mid ℓ t)

/-- Scaled coordinate map in score units. -/
def coord (C : CubeChart H d) (h : H) : Fin d → ℝ := scale q x m • C.coord h

section Lower

variable [Group H] (δ : ℝ) (C D : CubeChart H q.g)

/-- Success of a packing at one index. -/
structure LowOK (s : ListIdx q x m ℓ δ → H) : Prop where
  mem (u) : s u ∈ C.cube ℓ
  separate (u v : ListIdx q x m ℓ δ) : u.1 ≠ v.1 →
    sep m ≤ ‖coord q x m D (s u) - coord q x m D (s v)‖
  recenter : ∃ a : LowTile q x m ℓ → H, ∀ u : ListIdx q x m ℓ δ,
    a u.1 * s u ∈ D.cube (spot m) ∧
      coord q x m D (a u.1 * s u) = fun j => δ * centered (u.2 j)
  spanLower : span m / 2 ≤ ((count m δ : ℝ) - 1) * δ
  spanUpper : ((count m δ : ℝ) - 1) * δ ≤ span m

open Classical in
/-- The list for lower placement. -/
def sample : ListIdx q x m ℓ δ → H :=
  if h : ∃ s, LowOK q x m ℓ δ C D s then h.choose else fun _ => 1

end Lower

/-- Success of the cover at one index. -/
def CoverOK (K : ℝ) (C : CubeChart H q.g) : Prop :=
  ∀ h ∈ C.cube ℓ, ∃ t : CoverTile q x m ℓ K,
    ‖coord q x m C h - coord q x m C (center C ℓ t)‖ ≤ K / 2

end Points

section Line

variable {n : ℕ}

lemma abs_centered (i : Fin n) : |centered i| ≤ ((n : ℝ) - 1)/2 := by
  have l : 0 ≤ (i.val : ℝ) := by positivity
  have u : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold centered
  rw [abs_le]
  constructor <;> linarith

lemma sep_centered {i j : Fin n} (h : i ≠ j) : 1 ≤ |centered i - centered j| := by
  unfold centered
  rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with l|l
  · apply le_trans _ (neg_le_abs _)
    linarith [show (i.val : ℝ) + 1 ≤ j.val by exact_mod_cast l]
  · apply le_trans _ (le_abs_self _)
    linarith [show (j.val : ℝ) + 1 ≤ i.val by exact_mod_cast l]

lemma near_centered [NeZero n] {t δ : ℝ} (hp : 0 < δ) (h : |t| ≤ n * δ / 2) :
    ∃ i : Fin n, |centered i * δ - t| ≤ δ / 2 := by
  rw [abs_le] at h
  let x := (t + n * δ / 2) / δ
  have hx : 0 ≤ x := div_nonneg (by linarith) hp.le
  rcases lt_or_ge x n with l|r
  · refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr l⟩, ?_⟩
    simp only [centered, abs_le]
    constructor <;> linarith [(le_div_iff₀ hp).mp (Nat.floor_le hx),
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one x)]
  · have hn := NeZero.pos n
    refine ⟨⟨n-1,by omega⟩, ?_⟩
    simp only [centered,Nat.cast_sub hn,Nat.cast_one,abs_le]
    constructor <;> linarith [(le_div_iff₀ hp).mp r]

end Line

section Cubes

variable {H : Type} {d n : ℕ}

lemma mid_bound [NeZero n] {ℓ : ℝ} (hp : 0 < ℓ) (t : Fin d → Fin n) :
    ‖mid ℓ t‖ ≤ (ℓ - (ℓ / n)) / 2 := by
  have hn := NeZero.pos n
  have h : 0 < ℓ / n := by positivity
  have e : (n : ℝ) * (ℓ / n) = ℓ := by field_simp
  have h' := le_mul_of_one_le_left h.le (show (1:ℝ) ≤ n by exact_mod_cast NeZero.pos n)
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  rw [mid,Real.norm_eq_abs,abs_mul,abs_of_pos h]
  linarith [mul_le_mul_of_nonneg_right (abs_centered (t j)) h.le]

lemma center_mem [NeZero n] (C : CubeChart H d) {ℓ : ℝ} (hp : 0 < ℓ) (t : Fin d → Fin n) :
    center C ℓ t ∈ C.cube ℓ :=
  C.mem_cube ((mid_bound hp t).trans (by linarith [show 0 ≤ ℓ / n by positivity]))

lemma mid_sep [NeZero n] {ℓ : ℝ} (hp : 0 < ℓ) {t u : Fin d → Fin n} (h : t ≠ u) :
    ℓ / n ≤ ‖mid ℓ t - mid ℓ u‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  apply le_trans _ (norm_le_pi_norm _ j)
  have hn := NeZero.pos n
  have pos : 0 < ℓ / n := by positivity
  rw [Pi.sub_apply,mid,mid, ← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_pos pos]
  exact le_mul_of_one_le_left pos.le (sep_centered hj)

lemma mid_near (n : ℕ) [NeZero n] {ℓ : ℝ} (hp : 0 < ℓ) {v : Fin d → ℝ}
    (hv : ‖v‖ ≤ ℓ / 2) :
    ∃ t : Fin d → Fin n, ‖mid ℓ t - v‖ ≤ (ℓ / n) / 2 := by
  have hn := NeZero.pos n
  have h : 0 < ℓ / n := by positivity
  choose t ht using fun j => near_centered h (show |v j| ≤ n * (ℓ / n) / 2 by
    rw [show (n : ℝ) * (ℓ / n) = ℓ by field_simp]
    exact (norm_le_pi_norm v j).trans hv)
  exact ⟨t,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ht⟩

end Cubes

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
