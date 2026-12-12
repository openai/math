module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Local
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations

/-!
# Readings and parameters for the center recovery estimate

`turn` and `wound`: ordinary (phase) and nilpotent reading of a gate
over a cell. `orbit` uses the cyclic shift in place of nilpotent.
These are total functions, arbitrary if the matrix cannot be used;
see Spec for use on `Valid` inputs.

`WidthOK`: elementary parameter conditions ensuring adequate guard for
discarding the upper spill, on most windows; and enough (but not too
many) samples.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Window Presentation Filter Topology

variable {ι : Type}

abbrev length (P : ℕ) (m : ι → ℕ) (i : ι) : ℕ := P * m i

/-- Width conditions for center recovery. `u` and `v` are negative logarithms
of two radii. `ε` is the error unit; `L` a strip bound. `P` windows, each of
width `m`. Also require positive widths (NeZero). -/
structure WidthOK (w : ThermalScale ι) (P : ℕ) (m : ι → ℕ) (u v L ε : ℝ) : Prop where
  u_pos : 0 < u
  uv : u ≤ v
  one_L : 1 ≤ L
  pos : 0 < ε
  small : ε ≤ 1
  short : ∀ᶠ i in w.U, w.temp i * m i * v ≤ ε^2/L
  long : ∀ᶠ i in w.U, 1000 * L^3/ε^2 ≤ w.temp i * length P m i * u

variable {w : ThermalScale ι} {P : ℕ} {m : ι → ℕ} {u v L ε : ℝ}

/-- Windows with adequate spill guard. -/
def Good (L ε : ℝ) (p : Fin P) : Prop :=
  ε^2 * P ≤ 200 * L^2 * (P - (p.val : ℝ))

namespace WidthOK

variable (h : WidthOK w P m u v L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.one_L
lemma v_pos : 0 < v := h.u_pos.trans_le h.uv
lemma fee_pos : 0 < ε^2/L := div_pos (sq_pos_of_pos h.pos) h.L_pos
lemma fee_le : ε^2/L ≤ ε :=
  (div_le_iff₀ h.L_pos).mpr (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (h.small.trans h.one_L) h.pos.le)

lemma length_tendsto : Tendsto (length P m) w.U atTop := by
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  apply tendsto_atTop.2
  intro n
  have ht' : Tendsto (fun i => w.temp i * n * u) w.U (𝓝 0) := by
    simpa using (ht.mul_const (n : ℝ)).mul_const u
  have hb : 0 < 1000 * L^3/ε^2 :=
    div_pos (mul_pos (by norm_num) (pow_pos h.L_pos _)) (sq_pos_of_pos h.pos)
  filter_upwards [h.long, ht'.eventually (ge_mem_nhds hb)] with i hi hn
  exact_mod_cast le_of_mul_le_mul_left
    (le_of_mul_le_mul_right (hn.trans hi) h.u_pos) (w.temp_pos i)

lemma mild_belt [NeZero P] [∀ i, NeZero (m i)] (heat : w.temp = w.eps) :
    w.pace.Mild (fun i => Real.log ((belt P m).dim i)) := by
  apply Pace.mild_log_of_poly (r := 1) (C := P * (ε^2/L/v)) zero_le_one
  filter_upwards [h.short] with i hi
  refine ⟨(belt P m).dim_pos i, ?_⟩
  rw [Real.rpow_neg (w.eps_pos i).le, Real.rpow_one, mul_assoc, ← div_eq_mul_inv]
  have q : (m i : ℝ) ≤ ε^2/L/v/w.eps i :=
    (le_div_iff₀' (w.eps_pos i)).mpr ((le_div_iff₀ h.v_pos).mpr (by rwa [← heat]))
  rw [rack_dim (length P m), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left q (by positivity)

private lemma guard_calc {n d t : ℝ}
    (gp : ε^2 * n ≤ 200 * L^2 * d)
    (hl : 1000 * L^3/ε^2 ≤ t * n)
    (ht : 0 ≤ t) :
    5*L ≤ t*d := by
  have q := mul_pos (show (0:ℝ) < 200 by norm_num) (sq_pos_of_pos h.L_pos)
  apply le_of_mul_le_mul_left _ q
  calc
    _ = 1000 * L^3 := by ring
    _ ≤ t * n * ε^2 := (div_le_iff₀ (sq_pos_of_pos h.pos)).mp hl
    _ = t * (ε^2 * n) := by ring
    _ ≤ t * _ := mul_le_mul_of_nonneg_left gp ht
    _ = _ := by ring

lemma guard {p : Fin P} (gp : Good L ε p) {v' : ℝ} (hv : u ≤ v') :
    ∀ᶠ i in w.U, 4*L ≤ w.temp i * ((P - (p.val:ℝ) - 1) * m i * v') := by
  filter_upwards [h.short, h.long] with i hi hi'
  have gt := h.guard_calc (t := w.temp i * m i * u) gp (by
    convert hi' using 1
    unfold length
    push_cast
    ring) (mul_nonneg (mul_nonneg (w.temp_pos i).le (by positivity)) h.u_pos.le)
  have nn : 0 ≤ P - (p.val:ℝ) - 1 :=
    sub_nonneg.mpr (le_sub_iff_add_le'.mpr (by exact_mod_cast p.isLt))
  have jt : w.temp i * m i * u ≤ L :=
    (mul_le_mul_of_nonneg_left h.uv (mul_nonneg (w.temp_pos i).le (by positivity))).trans
      (hi.trans (h.fee_le.trans (h.small.trans h.one_L)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (mul_nonneg nn (Nat.cast_nonneg (m i)))) (w.temp_pos i).le)
  linear_combination gt + jt

omit h in
open Classical in
lemma bad_card :
    200 * L^2 * (({p : Fin P | ¬Good L ε p} : Finset _).card : ℝ) ≤ ε^2 * P := by
  let s : Finset (Fin P) := {p : Fin P | ¬Good L ε p}
  change 200 * L^2 * (s.card : ℝ) ≤ ε^2 * P
  rcases s.eq_empty_or_nonempty with h0 | hs
  · rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let p := s.min' hs
  have ne := (Finset.mem_filter.mp (s.min'_mem hs)).2
  apply le_trans _ (not_le.mp ne).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_sub p.isLt.le, ← Fin.card_Ici]
  exact Nat.cast_le.mpr <| Finset.card_le_card fun _ hp =>
    Finset.mem_Ici.mpr (Finset.min'_le _ _ hp)

/-- A deficit costing at most 10 L per window, and nonpositive on
good windows, costs at most ε²/L per window on average. -/
lemma deficit_sum (d : Fin P → ℝ) (b : ∀ p, d p ≤ 10*L)
    (k : ∀ p, Good L ε p → d p ≤ 0) :
    ∑ p, d p ≤ P * (ε^2/L) := by
  classical
  have q : (∑ p, d p) ≤ ∑ p : Fin P, if ¬Good L ε p then 10*L else 0 := by
    apply Finset.sum_le_sum
    intro p _
    split
    · exact b p
    · exact k p (not_not.mp ‹_›)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at q
  apply q.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h.L_pos).mpr
  have t := bad_card (P := P) (L := L) (ε := ε)
  have nn : 0 ≤ (ε^2 * P) := by positivity
  linear_combination t/20 + nn*19/20

end WidthOK

open ShiftedLattice Circuit Pairing

variable {W : Env ι} {X Y : ThermalReg W.thermalScale} [Sound]

/-- Cell push when it exists (else arbitrary). -/
def takeImage (Y : ThermalReg W.thermalScale) (x : Cell W X) (M : Mats Y.toFrame X) : Cell W Y :=
  Classical.epsilon fun y => Pushes x y M

/-- Read at the given phase. -/
def turn (r : ℝ) (θ : ι → Circle) (g : ∀ i, PolyGate (X i))
    (x : Cell W X) : Cell W X :=
  takeImage X x fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val

variable [HasCellAction]

/-- Modes register. -/
abbrev modes (W : Env ι) (n : ι → ℕ) [∀ i, NeZero (n i)] : ThermalReg W.thermalScale :=
  (rack n).post W

/-- Repeat over the modes. -/
abbrev motif (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Cell W X) :
    Cell W (modes W n ◇ X) :=
  cellO W (modes W n) ⊠ x

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

lemma vol_motif (x : Cell W X) : vol (motif n x) = vol x := by
  rw [motif, LatticeAction.vol_pack, vol_cellO, zero_add]

/-- Adjoin a spectator on the right. -/
abbrev adjoin {A : ThermalReg W.thermalScale} (z : Cell W (A ◇ X)) (b : Cell W Y) :
    Cell W (A ◇ X ◇ Y) :=
  run assocG (z ⊠ b)

lemma adjoin_motif (x : Cell W X) (b : Cell W Y) :
    adjoin (motif n x) b = motif n (x ⊠ b) :=
  run_assoc ..

lemma dist_adjoin {A : ThermalReg W.thermalScale} (x y : Cell W (A ◇ X)) (b : Cell W Y) :
    dist (adjoin x b) (adjoin y b) = dist x y := by simp [adjoin]

/-- Nilpotent reading. -/
def wound (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W (modes W n ◇ X) :=
  takeImage _ (motif n x) fun i => wind r (n i) (g i).val

/-- Cyclic reading. -/
def orbit (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W (modes W n ◇ X) :=
  takeImage _ (motif n x) fun i => loop r (n i) (g i).val

/-- Inputs to a reading. No bounds yet. Same term, states, gates and
radius will be used in all three readings. -/
structure ModeSeries (W : Env ι) [Sound] (X : ThermalReg W.thermalScale) where
  α : Type*
  r : ℝ
  x : α → Cell W X
  g : α → ∀ i, PolyGate (X i)
  term : Term α

namespace ModeSeries

variable (S : ModeSeries W X)

/-- Circle reading. -/
abbrev point (θ : ι → Circle) : Cell W X :=
  S.term.read fun i => turn S.r θ (S.g i) (S.x i)

/-- Nilpotent reading. -/
abbrev nil (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W (modes W n ◇ X) :=
  S.term.read fun i => wound S.r n (S.g i) (S.x i)

/-- Cyclic reading. -/
abbrev cyclic (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W (modes W n ◇ X) :=
  S.term.read fun i => orbit S.r n (S.g i) (S.x i)

/-- Bound conditions on the reading.

* Uniform cost bound B on the phase gates and inverses; state distances
  bounded by B.
* Fractional degree at most a.
* Error budget ε covers these times the term size. -/
structure Tuned (n : ι → ℕ) (ε B a : ℝ) : Prop where
  one_B : 1 ≤ B
  a_pos : 0 < a
  budget : a * S.term.size * B^2 ≤ ε^2/16
  bounded : ∀ i ∈ S.term.support, dist (S.x i) (cellO W X) ≤ B
  valid : ∀ i ∈ S.term.support, Valid W.thermalScale X S.r (S.g i) B
  thin : ∀ i ∈ S.term.support, Thin W.thermalScale X (S.g i) n a

end ModeSeries
end OAI.NumberTheory.Transcendence.Schanuel.Winding
