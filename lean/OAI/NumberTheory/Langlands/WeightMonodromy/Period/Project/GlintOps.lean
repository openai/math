module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Project.Projector
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WPeriod
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.MasterBounds
import OAI.NumberTheory.Langlands.Ainf.GaussBasic

/-!
# Transporting paint tests

* Transported edges vanish after evaluation if the map still sees
  the barrier very deeply.
* Transported shallow scalars become units if the width after the
  same rescaling is not too small.
* Tickwise criteria for matrix equations and units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Project

open ArithmeticGeometry.Langlands

open Matrix Filter

variable {r : Run}

local notation "C♭" => Tilt r.P.p (Cp r.P.p)
local notation "O♭" => unitBall C♭

namespace Glint

def ball (g : Glint r) : O♭ →+* O♭ :=
  (g.y.comp (unitBall C♭).subtype).codRestrict _ (fun a => g.int a a.prop)

def witt (g : Glint r) : AinfC r.P.p →+* AinfC r.P.p :=
  WittVector.map g.ball

lemma clear_y {g : Glint r} {k} (hg : g.Clear k) (a) :
    ‖g.y a ^ r.P.Q ^ k‖ = ‖a‖ := by
  rw [Spread.Q, r.P.q_eq, ← pow_mul]
  exact hg a

lemma q_pos (r : Run) (k : ℕ) : (0 : ℝ) < (r.P.Q ^ k : ℕ) := by
  exact_mod_cast pow_pos (zero_lt_one.trans (one_lt_resCard _)) k

lemma Clear.depth {g : Glint r} {k} (hg : g.Clear k) {a : C♭} {d}
    (ha : Depth r.P.p a d) : Depth r.P.p (g.y a) (d / (r.P.Q ^ k : ℕ)) := by
  obtain ⟨e, he⟩ := exists_depth r.P.p ((map_ne_zero g.y).mpr ha.shallow.ne_zero)
  have eq := (he.pow _).unique (ha.of_norm_eq (clear_y hg a))
  rw [← eq, mul_div_cancel_left₀ _ (q_pos r k).ne']
  exact he

lemma Clear.low {g : Glint r} {k} (hg : g.Clear k) {a : AinfC r.P.p} {s d : ℝ}
    (hs : 0 < s) (ha : Ainf.Low (s / (r.P.Q ^ k : ℕ)) a d) :
    Ainf.Low s (g.witt a) d := by
  have hp := q_pos r k
  obtain ⟨i, hi⟩ := (Ainf.low_iff_digit (div_pos hs hp)).mp ha
  obtain ⟨e, he⟩ := exists_depth r.P.p hi.ne_zero
  refine (Ainf.low_iff_digit hs).mpr ⟨i, ?_⟩
  rw [witt, WittVector.map_digit]
  exact (hg.depth he).shallow.mono ((div_le_iff₀ hp).mpr ((he.deep.le hi).trans_eq
    (by rw [div_div_eq_mul_div, div_mul_eq_mul_div])))

lemma witt_self (r : Run) : (self r).witt = RingHom.id _ :=
  WittVector.map_id _

def paint (g : Glint r) {b : Bool} : Sq r b →+* Sq r b :=
  (Paint.map _ g.witt).mapMatrix

lemma paint_self {b} (x : Sq r b) : (self r).paint x = x := by
  rw [paint, witt_self]
  exact Matrix.ext fun _ _ => Paint.map_id _

end Glint

/-- Barrier alone is killed; needn't control residual width loss. -/
def Sees (y : Family r) (w : Window) : Prop :=
  ∀ a : ℝ, ∀ᶠ i in UFrame.omega.f,
    Deep r.P.p ((y i).ball (Tilt.pFlat r.P.p)).val (a * r.energy w i)

lemma sees_of {y : Family r} {w} (h : ∀ i, ∃ k, (y i).Clear k ∧ r.P.Q ^ k ≤ r.win w i) :
    Sees y w := by
  intro a
  filter_upwards [r.huge_real a] with i ha
  obtain ⟨k, hk, hw⟩ := h i
  have hd : Depth r.P.p (Tilt.pFlat r.P.p).val 1 := by
    rw [Depth, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one]
    exact Tilt.norm_pFlat _
  refine (hk.depth hd).deep.mono ((mul_le_mul_of_nonneg_right ha
    (r.energy_pos _ _).le).trans ?_)
  rw [Run.energy, Dial.energy, ← div_eq_mul_inv,
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (r.win_pos _ _) (r.dial i).Z_pos))
      (Glint.q_pos r k), one_mul, mul_comm]
  exact_mod_cast Nat.mul_le_mul hw
    (show r.t i ≤ (r.dial i).Z from Nat.lt_two_pow_self.le)

lemma sees_still (r : Run) (w) : Sees (still r) w :=
  sees_of fun i => ⟨0, fun _ => by rw [Glint.twist_apply, mul_zero, pow_zero, pow_one]; rfl,
    by rw [pow_zero]; exact r.win_pos _ _⟩

lemma Admits.sees {y : Family r} {w} (h : Admits y w) : Sees y w := by
  obtain ⟨_, h⟩ := h
  exact sees_of fun i => ⟨_, (h i).1, (h i).2.1⟩

lemma admits_still_second (r : Run) : Admits (still r) .second := by
  refine ⟨fun _ => 0, fun i => ⟨fun a => ?_, ?_, ?_⟩⟩
  · rw [Glint.twist_apply, mul_zero, pow_zero, pow_one]; rfl
  · rw [pow_zero]; exact r.win_pos _ _
  · rw [pow_zero, mul_one]; exact (r.dial_positive i).win_second_le

lemma map_smul' {R S n : Type} [Ring R] [Ring S] [DecidableEq n] [Fintype n]
    (f : R →+* S) (x : R) (A : Matrix n n R) :
    f.mapMatrix (x • A) = f x • f.mapMatrix A :=
  Matrix.ext fun _ _ => map_mul f x _

lemma map_proj {R S n : Type} [Ring R] [Ring S] [DecidableEq n] [Fintype n]
    (f : R →+* S) (t : Finset n) : f.mapMatrix (proj t) = proj t := by
  ext i j
  change f (proj t i j) = _
  simp [proj, diagonal_apply, apply_ite f]

variable {b : Bool}

/-- Tick evaluation. -/
def tick (i : ℕ) : r.Pigment b →+* Sq r b :=
  (Pi.evalRingHom _ i).mapMatrix

lemma tick_ext {x y : r.Pigment b} (h : ∀ i, tick i x = tick i y) : x = y := by
  ext d e i
  exact congrArg (fun a => a d e) (h i)

lemma tick_smul (i : ℕ) (z : r.Dye b) (x : r.Pigment b) :
    tick i (z • x) = z i • tick i x := rfl

lemma tick_packet (i : ℕ) (a : ℕ → Sq r b) : tick i (packet a) = a i := rfl

lemma tick_proj (i : ℕ) (s : Finset (Fin r.P.d)) :
    tick (r := r) (b := b) i (proj s) = proj s := map_proj _ _

lemma tick_coeffDye (i : ℕ) (a) :
    tick i (r.coeffDye b a) = (Paint.ofO _ _).mapMatrix (a i) := rfl

/-- If the ticks of two pigments are the respective transports of edges,
they have equal evaluations. -/
lemma Sees.edge {y : Family r} {w} (hy : Sees y w)
    (had : (r.P.sheet b).ell = r.P.p) {x z : r.Pigment b}
    (h : ∀ᶠ i in UFrame.omega.f, ∃ a c, tick i x = (y i).paint a ∧
      tick i z = (y i).paint c ∧ Paint.Edge (r.height i b) a c) :
    r.EqAt w x z := by
  intro R _ F hF
  let D : r.Dye b := fun i => Paint.scalar _
    (WittVector.teichmuller r.P.p ((y i).ball (Tilt.pFlat _)))
  let H : r.Dye b := fun i => r.P.p ^ r.height i b
  have d : F D = 0 := hF.deep had _ hy
  have hgt : F H = 0 := hF.height had
  ext j k
  obtain ⟨s, hs, hs'⟩ := eventually_iff_exists_mem.mp h
  have part (i) (hi : i ∈ s) :
      ∃ a c, x j k i - z j k i = D i * a + H i * c := by
    obtain ⟨A, C, hx, hz, edge⟩ := hs' i hi
    obtain ⟨a, c, he⟩ := edge j k
    let f := Paint.map (r.P.sheet b) (y i).witt
    have hd : f (Paint.barrier _ _) = D i := by
      rw [Paint.barrier]
      dsimp only [f]
      rw [Paint.map_scalar, Glint.witt, WittVector.map_teichmuller]
    refine ⟨f a, f c, ?_⟩
    change tick i x j k - tick i z j k = _
    rw [hx, hz]
    change f _ - f _ = _
    rw [← map_sub, he, map_add, map_mul, map_mul, hd, map_pow, map_natCast]
  choose! a c he using part
  have zero : F ((x j k - z j k) - (D * a + H * c)) = 0 := hF.adic_zero had _
    (mem_of_superset hs (by
      intro i hi
      change Paint.adic ((x j k i - z j k i) - (D i * a i + H i * c i)) = 0
      rw [he i hi, sub_self, map_zero]))
  rw [map_sub, map_sub, map_add, map_mul, map_mul, d, hgt, zero_mul, zero_mul,
    add_zero, sub_zero, sub_eq_zero] at zero
  exact zero

lemma edge (w) (had : (r.P.sheet b).ell = r.P.p) {x z : r.Pigment b}
    (h : ∀ᶠ i in UFrame.omega.f, Paint.Edge (r.height i b) (tick i x) (tick i z)) :
    r.EqAt w x z := (sees_still r w).edge had (h.mono fun _ hi =>
      ⟨_, _, (Glint.paint_self _).symm, (Glint.paint_self _).symm, hi⟩)

def Strong (w : Window) (c : r.Dye b) : Prop :=
  ∀ {R : Type} [Ring R] (F : r.Dye b →+* R), r.TrueDye w F → IsUnit (F c)

lemma unit_scalar {R n : Type} [Ring R] [Fintype n] [DecidableEq n] {x : R} (h : IsUnit x) :
    IsUnit (x • (1 : Matrix n n R)) := by
  rw [smul_one_eq_diagonal, ← scalar_apply]
  exact h.map _

lemma Strong.smul {w} {c : r.Dye b} (hc : Strong w c) {x : r.Pigment b}
    (hx : r.UnitAt w x) : r.UnitAt w (c • x) := by
  intro R _ F hF
  have unit : IsUnit (F c • (1 : BoxMat r.P.d R)) := unit_scalar (hc F hF)
  rw [map_smul', transpose_smul]
  obtain ⟨h₁, h₂⟩ := hx F hF
  exact ⟨by simpa only [smul_mul, one_mul] using unit.mul h₁,
    by simpa only [smul_mul, one_mul] using unit.mul h₂⟩

lemma Strong.inv {w} {c : r.Dye b} (hc : Strong w c) {x z : r.Pigment b}
    (hr : r.EqAt w (x * z) (c • 1)) (hl : r.EqAt w (z * x) (c • 1)) :
    r.UnitAt w x := by
  intro R _ F hF
  have unit : IsUnit (F c • (1 : BoxMat r.P.d R)) := unit_scalar (hc F hF)
  have claim (a d : BoxMat r.P.d R) (h : a * d = F c • 1) (h' : d * a = F c • 1) :
      IsUnit a :=
    (((show Commute a d from h.trans h'.symm).isUnit_mul_iff).mp (h ▸ unit)).1
  have rev (x y : r.Pigment b) : (F.mapMatrix (x * y))ᵀ = (F.mapMatrix y)ᵀ * (F.mapMatrix x)ᵀ := by
    change F.mapMatrix ((x * y)ᵀ) = _
    rw [transpose_mul, map_mul]
    rfl
  specialize hr F hF; specialize hl F hF
  rw [map_smul', map_one] at hr hl
  constructor
  · rw [map_mul] at hr hl
    exact claim _ _ hr hl
  exact claim _ (F.mapMatrix z)ᵀ
    (by rw [← rev, hl, transpose_smul, transpose_one])
    (by rw [← rev, hr, transpose_smul, transpose_one])

lemma Admits.strong {y : Family r} {w} (hy : Admits y w)
    (had : (r.P.sheet b).ell = r.P.p) {K : ℕ} {a : ℕ → AinfC r.P.p}
    (h : ∀ i j, K * (j + 1) ≤ r.height i b →
      Ainf.Low ((r.P.p : ℝ) ^ j) (a i) (K * ((j : ℝ) + 1))) :
    Strong (r := r) (b := b) w (fun i => Paint.scalar _ ((y i).witt (a i))) := by
  intro R _ F hF
  apply hF.shallow had
  intro ε he
  obtain ⟨k, hk⟩ := hy
  filter_upwards [r.height_shallow b K (Nat.cast_nonneg _) (lt_min he zero_lt_one),
    r.height_cap b] with i hi cap
  obtain ⟨clear, _, width⟩ := hk i
  have hε := hi.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  have h1 := hi.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  rw [one_mul] at h1
  specialize h i (r.t i ^ 4) (by exact_mod_cast h1)
  rw [Nat.cast_pow] at h
  have hs := div_pos (Nat.cast_pos (α := ℝ) |>.mpr (r.c.height_pos (r.t_pos i) b))
    (r.energy_pos w i)
  have q := Glint.q_pos r (k i)
  refine clear.low hs ((h.mono hε).down (div_pos hs q) ?_)
  rw [div_le_iff₀ q, Run.energy, Dial.energy, div_inv_eq_mul]
  have cmp := Nat.mul_le_mul_left (r.height i b) (Nat.mul_le_mul_right (r.dial i).Z width)
  rw [mul_right_comm _ (r.P.Q ^ k i), ← mul_assoc _ _ (r.P.Q ^ k i)] at cmp
  exact_mod_cast cmp.trans (Nat.mul_le_mul_right _ cap)

end Project
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
