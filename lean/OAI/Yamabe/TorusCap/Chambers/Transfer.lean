module

public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.TorusCap.Chambers.Chamber

namespace OAI

/-!
# Certified arithmetic transport

## Certificate format for the lifted-alcove calculation

The wall law implies the following rule: if every sector except one
has the property "degree vanishes if defined", then that sector too
has the property. Our certificate builds a finite list of chambers
with this property. Some entries are initialized from degree-two
labels; each further entry uses one application of the rule to
earlier entries. This suffices for the degree-three goal labels.

Everything is checked in units 1/24 turn. We specify each chamber
by a single explicit interior sample (specifying also its floors).
-/

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

/-! ## Small universal loops -/

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f
def anyFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).any f

def allWeights (f : Weight → Bool) : Bool :=
  (allFin fun a => allFin fun b => allFin fun c => f (.inl (a,b,c))) &&
  (allFin fun a => allFin fun b => allFin fun c => f (.inr (a,b,c)))

/-! ## Point checks -/

structure Sample where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Sample

def coord (x : Sample) : Fin 4 → ℤ := ![x.a, x.b, x.c, x.d]

def numerator (x : Sample) (w : Weight) : ℤ :=
  w.coeff 0 * x.a + w.coeff 1 * x.b + w.coeff 2 * x.c + w.coeff 3 * x.d

def floors (x : Sample) (w : Weight) : ℤ := x.numerator w / 24

def inside (x : Sample) : Bool :=
  (allFin fun i : Fin 3 => 0 < x.coord i.castSucc && x.coord i.castSucc < 12) &&
  (-24 < x.d && x.d < 24) &&
  allWeights (fun w =>
    24 * x.floors w < x.numerator w && x.numerator w < 24 * (x.floors w + 1))

def valid (x : Sample) : Bool :=
  (allFin fun i : Fin 3 => 0 ≤ x.coord i.castSucc && x.coord i.castSucc ≤ 12) &&
  (-24 ≤ x.d && x.d ≤ 24)

def incident (x z : Sample) : Bool :=
  z.valid &&
  allWeights (fun w =>
    24 * x.floors w ≤ z.numerator w && z.numerator w ≤ 24 * (x.floors w + 1))

def onGrid (x : Sample) : Bool := x.valid && allFin (fun i => x.coord i % 2 == 0)

def initial (x : Sample) : Bool :=
  x.onGrid &&
  (anyFin fun i : Fin 3 => x.coord i.castSucc != 6) &&
  allWeights (fun w => x.numerator w % 12 == 6)

end Sample

/-! ## Wall checks -/

structure Crossing where
  z : Sample
  axis : Fin 3
  n : ℕ
  weight : Fin n → Weight

def Crossing.axial (c : Crossing) : Bool :=
  allFin (fun i =>
    (c.weight i).coeff c.axis.castSucc ==
      ((if c.z.coord c.axis.castSucc == 0 then (1 : ℤ) else -1) *
        ((c.n : ℤ) - 1 - 2 * i.val)))

def Crossing.constant (c : Crossing) : Bool :=
  allFin (fun k => k == c.axis.castSucc ||
    allFin (fun i => allFin fun j => (c.weight i).coeff k == (c.weight j).coeff k))

def Crossing.moving (c : Crossing) : Bool :=
  anyFin (fun k => k != c.axis.castSucc && allFin (fun i => (c.weight i).coeff k != 0))

def Crossing.roots (c : Crossing) : Bool :=
  allFin (fun k : Fin 3 => (2 * c.z.coord k.castSucc % 24 == 0) == (k == c.axis))

/-- Avoid relying on exposure of the library's sum-type equality. -/
def sameWeight : Weight → Weight → Bool
  | .inl a, .inl b => a == b
  | .inr a, .inr b => a == b
  | _, _ => false

def Crossing.resonant (c : Crossing) : Bool :=
  allWeights (fun w => (c.z.numerator w % 24 == 0) ==
    anyFin (fun i => sameWeight w (c.weight i) || sameWeight w (c.weight i).flip))

def Crossing.plus (c : Crossing) (k : Fin (c.n+1)) (x : Sample) : Bool :=
  allWeights (fun w => (c.z.numerator w == 24 * x.floors w) ==
    anyFin (fun i => sameWeight w (if i.val < k.val then c.weight i else (c.weight i).flip)))

def Crossing.check (c : Crossing) (x : Fin (c.n+1) → Sample) : Bool :=
  c.z.onGrid && (c.n == 2 || c.n == 3) && c.axial && c.constant && c.moving &&
  c.roots && c.resonant && allFin (fun k => (x k).incident c.z && c.plus k (x k))

/-! ## WallTable -/

inductive Instruction (m : ℕ)
  | leaf (z : Sample)
  | wall (c : Crossing) (k : Fin (c.n+1)) (rows : Fin (c.n+1) → Fin m)

def Instruction.check {m : ℕ} (x : Fin m → Sample) (i : Fin m) : Instruction m → Bool
  | .leaf z => z.initial && (x i).incident z
  | .wall c k rows =>
      rows k == i &&
      (allFin fun j => j == k || rows j < i) &&
      c.check (fun j => x (rows j))

def label (a b c : Fin 2) (d : Fin 3) : Sample :=
  ⟨![4,12] a, ![4,12] b, ![4,12] c, ![-8,0,8] d⟩

structure WallTable (m : ℕ) where
  table : Fin m → Sample × Instruction m
  goal : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin m

namespace WallTable

variable {m : ℕ}

def sample (L : WallTable m) (i : Fin m) : Sample := (L.table i).1

def check (L : WallTable m) : Bool :=
  (allFin fun i => (L.sample i).inside) &&
  (allFin fun i => Instruction.check L.sample i (L.table i).2) &&
  (allFin fun a => allFin fun b => allFin fun c => allFin fun d =>
    (a == 0 && b == 0 && c == 0 && d == 1) ||
    (L.sample (L.goal a b c d)).incident (label a b c d))

end WallTable

end Yamabe.TorusCap.Chambers.Certificate

/-!
## Lifted-alcove certificate

Found by searching walls at centers on the 1/12 grid and propagating the vanishing
rule. Only verification of the displayed data is needed.

Rows are in construction order. First comes the interior sample.
* leaf: gives an incident initial label.
* wall: center sample, simple axis, length and weights of string;
  current cut index in 0..length; list of sector row numbers in cut order
  (all but current already established).

Goal table indexed by (A,B,C,D) labels, each coordinate in increasing order.
Entry for the active label is ignored.
-/

namespace Yamabe.TorusCap.Chambers.Certificate

private def certificate : WallTable 37 where
  table :=
    ![
      -- 0
      (⟨1, 1, 3, -20⟩, .leaf ⟨6, 0, 12, -12⟩),
      -- 1
      (⟨3, 1, 1, -18⟩, .leaf ⟨6, 0, 0, -12⟩),
      -- 2
      (⟨1, 1, 1, -20⟩, .wall
        ⟨⟨10, 0, 10, -12⟩, 1, 2, ![.inl (0, 0, 1), .inl (0, 1, 1)]⟩
        1 ![0, 2, 1]),
      -- 3
      (⟨1, 3, 1, -16⟩, .wall
        ⟨⟨2, 2, 0, -8⟩, 2, 2, ![.inl (0, 1, 0), .inl (0, 1, 1)]⟩
        0 ![3, 2, 1]),
      -- 4
      (⟨1, 3, 1, -4⟩, .leaf ⟨0, 6, 0, -6⟩),
      -- 5
      (⟨1, 3, 1, -6⟩, .wall
        ⟨⟨0, 4, 2, -8⟩, 0, 2, ![.inr (0, 0, 0), .inr (1, 0, 0)]⟩
        1 ![3, 5, 4]),
      -- 6
      (⟨3, 1, 1, 0⟩, .leaf ⟨12, 0, 6, 6⟩),
      -- 7
      (⟨8, 5, 1, -7⟩, .leaf ⟨12, 6, 0, -6⟩),
      -- 8
      (⟨3, 1, 1, -2⟩, .wall
        ⟨⟨12, 4, 6, -4⟩, 0, 2, ![.inr (1, 0, 1), .inr (0, 0, 1)]⟩
        1 ![6, 8, 7]),
      -- 9
      (⟨3, 1, 1, -4⟩, .wall
        ⟨⟨10, 0, 8, -10⟩, 1, 3, ![.inr (0, 0, 0), .inr (0, 1, 0), .inr (0, 2, 0)]⟩
        1 ![1, 9, 8, 6]),
      -- 10
      (⟨1, 1, 1, -2⟩, .wall
        ⟨⟨4, 4, 0, -6⟩, 2, 2, ![.inl (0, 1, 0), .inl (0, 1, 1)]⟩
        1 ![5, 10, 9]),
      -- 11
      (⟨1, 1, 3, 4⟩, .leaf ⟨6, 0, 12, 12⟩),
      -- 12
      (⟨3, 1, 1, 6⟩, .leaf ⟨6, 0, 0, 12⟩),
      -- 13
      (⟨1, 1, 1, 4⟩, .wall
        ⟨⟨10, 0, 10, 12⟩, 1, 2, ![.inl (0, 0, 1), .inl (0, 1, 1)]⟩
        1 ![11, 13, 12]),
      -- 14
      (⟨1, 3, 1, 8⟩, .wall
        ⟨⟨2, 2, 0, 16⟩, 2, 2, ![.inl (0, 1, 0), .inl (0, 1, 1)]⟩
        0 ![14, 13, 12]),
      -- 15
      (⟨1, 3, 1, 2⟩, .leaf ⟨0, 6, 0, 6⟩),
      -- 16
      (⟨1, 3, 1, 6⟩, .wall
        ⟨⟨0, 4, 2, 8⟩, 0, 2, ![.inr (0, 0, 1), .inr (1, 0, 1)]⟩
        1 ![14, 16, 15]),
      -- 17
      (⟨8, 5, 1, 7⟩, .leaf ⟨12, 6, 0, 6⟩),
      -- 18
      (⟨3, 1, 1, 2⟩, .wall
        ⟨⟨12, 4, 6, 4⟩, 0, 2, ![.inr (1, 0, 0), .inr (0, 0, 0)]⟩
        1 ![6, 18, 17]),
      -- 19
      (⟨3, 1, 1, 4⟩, .wall
        ⟨⟨10, 0, 8, 10⟩, 1, 3, ![.inr (0, 0, 1), .inr (0, 1, 1), .inr (0, 2, 1)]⟩
        1 ![12, 19, 18, 6]),
      -- 20
      (⟨1, 1, 1, 2⟩, .wall
        ⟨⟨4, 4, 0, 10⟩, 2, 2, ![.inl (0, 1, 0), .inl (0, 1, 1)]⟩
        1 ![16, 20, 19]),
      -- 21
      (⟨1, 2, 4, -2⟩, .leaf ⟨0, 6, 12, -6⟩),
      -- 22
      (⟨1, 1, 3, -2⟩, .wall
        ⟨⟨0, 4, 10, -8⟩, 0, 2, ![.inr (0, 0, 0), .inr (1, 0, 0)]⟩
        1 ![0, 22, 21]),
      -- 23
      (⟨1, 2, 4, 2⟩, .leaf ⟨0, 6, 12, 6⟩),
      -- 24
      (⟨1, 1, 3, 0⟩, .wall
        ⟨⟨0, 8, 10, 0⟩, 0, 2, ![.inr (0, 1, 0), .inr (1, 1, 0)]⟩
        1 ![21, 24, 23]),
      -- 25
      (⟨1, 1, 3, 2⟩, .wall
        ⟨⟨0, 4, 10, 8⟩, 0, 2, ![.inr (0, 0, 1), .inr (1, 0, 1)]⟩
        1 ![11, 25, 23]),
      -- 26
      (⟨1, 7, 1, -12⟩, .leaf ⟨6, 12, 0, -12⟩),
      -- 27
      (⟨3, 11, 1, 0⟩, .leaf ⟨6, 12, 0, 0⟩),
      -- 28
      (⟨1, 7, 1, 12⟩, .leaf ⟨6, 12, 0, 12⟩),
      -- 29
      (⟨3, 11, 11, -18⟩, .leaf ⟨6, 12, 12, -12⟩),
      -- 30
      (⟨3, 11, 11, 0⟩, .leaf ⟨12, 12, 6, 6⟩),
      -- 31
      (⟨3, 11, 11, 6⟩, .leaf ⟨6, 12, 12, 12⟩),
      -- 32
      (⟨8, 6, 11, -7⟩, .leaf ⟨12, 6, 12, -6⟩),
      -- 33
      (⟨3, 1, 5, 0⟩, .leaf ⟨6, 0, 12, 0⟩),
      -- 34
      (⟨3, 1, 3, 0⟩, .wall
        ⟨⟨10, 0, 10, 8⟩, 1, 2, ![.inl (0, 0, 1), .inl (0, 1, 1)]⟩
        1 ![33, 34, 6]),
      -- 35
      (⟨10, 4, 11, -1⟩, .wall
        ⟨⟨10, 2, 12, 4⟩, 2, 2, ![.inl (0, 0, 1), .inl (0, 0, 0)]⟩
        2 ![33, 34, 35]),
      -- 36
      (⟨8, 6, 11, 5⟩, .leaf ⟨12, 6, 12, 6⟩)]
  goal :=
    ![![![![10, 0, 20], ![22, 24, 25]], ![![26, 27, 28], ![29, 30, 31]]],
      ![![![7, 6, 17], ![32, 35, 36]], ![![30, 30, 30], ![30, 30, 30]]]]

theorem certificate_ok : ∃ L : WallTable 37, L.check = true :=
  ⟨certificate, by decide +kernel⟩

end Yamabe.TorusCap.Chambers.Certificate

/-!
## Soundness of the lifted-alcove check; transport
-/

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

noncomputable section

theorem allFin_true {n} (f : Fin n → Bool) : allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin]

theorem anyFin_true {n} (f : Fin n → Bool) : anyFin f = true ↔ ∃ i, f i = true := by
  simp [anyFin]

theorem allWeights_true (f : Weight → Bool) :
    allWeights f = true ↔ ∀ w, f w = true := by
  simp only [allWeights, Bool.and_eq_true, allFin_true]
  constructor
  · rintro ⟨h₁, h₂⟩ (⟨a,b,c⟩ | ⟨a,b,c⟩)
    · exact h₁ a b c
    · exact h₂ a b c
  · intro h
    exact ⟨fun _ _ _ => h _, fun _ _ _ => h _⟩

theorem sameWeight_true (w v : Weight) : sameWeight w v = true ↔ w = v := by
  cases w <;> cases v <;> simp [sameWeight]

/-! ## Samples to real chambers -/

def scale (x : ℤ) : ℝ := x / 24

theorem scale_strictMono : StrictMono scale :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 24)).2 (by exact_mod_cast h)

theorem scale_int (n : ℤ) : scale (24 * n) = n := by
  unfold scale
  push_cast
  ring

theorem scale_isIntegral (x : ℤ) : (∃ n : ℤ, scale x = n) ↔ x % 24 = 0 := by
  rw [← Int.dvd_iff_emod_eq_zero]
  exact exists_congr fun n => by rw [← scale_int n, scale_strictMono.injective.eq_iff]

theorem scale_two_mul (x : ℤ) : scale (2 * x) = 2 * scale x := by
  unfold scale
  push_cast
  ring

theorem scale_Ioo {a b x : ℤ} (h : a < x ∧ x < b) :
    scale x ∈ Set.Ioo (scale a) (scale b) :=
  ⟨scale_strictMono h.1, scale_strictMono h.2⟩

theorem scale_Icc {a b x : ℤ} (h : a ≤ x ∧ x ≤ b) :
    scale x ∈ Set.Icc (scale a) (scale b) :=
  ⟨scale_strictMono.monotone h.1, scale_strictMono.monotone h.2⟩

theorem scale0 : scale 0 = 0 := by norm_num [scale]
theorem scale6 : scale 6 = 1/4 := by norm_num [scale]
theorem scale12 : scale 12 = 1/2 := by norm_num [scale]
theorem scale24 : scale 24 = 1 := by norm_num [scale]
theorem scaleNeg24 : scale (-24) = -1 := by norm_num [scale]

namespace Sample

def turns (x : Sample) : TorusAngles := fun i => scale (x.coord i)

theorem eval_turns (x : Sample) (w : Weight) :
    w.eval x.turns = scale (x.numerator w) := by
  simp [Weight.eval, TorusAngles.pairing, Fin.sum_univ_four, turns, coord, numerator, scale]
  ring

theorem mem_open (x : Sample) (hx : x.inside = true) : x.turns ∈ openCell x.floors := by
  simp only [inside, Bool.and_eq_true, allFin_true, allWeights_true, decide_eq_true_eq] at hx
  refine ⟨⟨fun i => ?_, ?_⟩, fun w => ?_⟩
  · simpa only [scale0, scale12] using! scale_Ioo (hx.1.1 i)
  · simpa only [scale24, scaleNeg24] using! scale_Ioo hx.1.2
  · rw [eval_turns]
    simpa only [scale_int, Int.cast_add, Int.cast_one] using scale_Ioo (hx.2 w)

def chamber (x : Sample) (hx : x.inside = true) : Chamber :=
  ⟨x.floors, x.turns, x.mem_open hx⟩

theorem mem_alcove (x : Sample) (hx : x.valid = true) : x.turns ∈ alcove := by
  simp only [valid, Bool.and_eq_true, allFin_true, decide_eq_true_eq] at hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [scale0, scale12] using! scale_Icc (hx.1 i)
  · simpa only [scale24, scaleNeg24] using! scale_Icc hx.2

theorem mem_chamber {x z : Sample} (hx : x.inside = true) (h : x.incident z = true) :
    z.turns ∈ (x.chamber hx).cell := by
  simp only [incident, Bool.and_eq_true, allWeights_true, decide_eq_true_eq] at h
  refine ⟨z.mem_alcove h.1, fun w => ?_⟩
  rw [eval_turns]
  simpa only [scale_int, Int.cast_add, Int.cast_one] using! scale_Icc (h.2 w)

theorem mem_grid (x : Sample) (hx : x.onGrid = true) : x.turns ∈ grid := by
  simp only [onGrid, Bool.and_eq_true, allFin_true, beq_iff_eq] at hx
  refine ⟨x.mem_alcove hx.1, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (hx.2 i)
  use k
  unfold turns scale
  rw [hk]
  push_cast
  ring

theorem mem_inactive (x : Sample) (hx : x.initial = true) : x.turns ∈ inactive₂ := by
  simp only [initial, Bool.and_eq_true, anyFin_true, bne_iff_ne, allWeights_true, beq_iff_eq] at hx
  refine ⟨x.mem_grid hx.1.1, ?_, fun w => ?_⟩
  · obtain ⟨i, hi⟩ := hx.1.2
    use i
    rw [← scale6]
    exact scale_strictMono.injective.ne hi
  · have hw := hx.2 w
    have : ∃ k : ℤ, x.numerator w = 12 * k + 6 := ⟨x.numerator w / 12, by omega⟩
    obtain ⟨k, hk⟩ := this
    use k
    rw [eval_turns, hk]
    unfold scale
    push_cast
    ring

theorem upper_turns (x : Sample) (i : Fin 3) :
    upper x.turns i = (x.coord i.castSucc == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [upper, decide_eq_true_eq, beq_iff_eq]
  rw [turns, ← scale0, scale_strictMono.injective.eq_iff]

end Sample

/-! ## Extracting a valid Wall -/

namespace Crossing

variable (c : Crossing)

theorem roots_true (h : c.roots = true) (k : Fin 3) :
    (∃ m : ℤ, 2 * c.z.turns k.castSucc = m) ↔ k = c.axis := by
  simp only [Sample.turns, ← scale_two_mul, scale_isIntegral]
  unfold roots at h
  rw [allFin_true] at h
  simpa only [beq_iff_eq] using Bool.eq_iff_iff.mp (beq_iff_eq.mp (h k))

theorem resonant_true (h : c.resonant = true) (w : Weight) :
    (∃ m : ℤ, w.eval c.z.turns = m) ↔ ∃ i, w = c.weight i ∨ w = (c.weight i).flip := by
  simp only [Sample.eval_turns, scale_isIntegral]
  unfold resonant at h
  rw [allWeights_true] at h
  simpa only [beq_iff_eq, anyFin_true, Bool.or_eq_true, sameWeight_true]
    using Bool.eq_iff_iff.mp (beq_iff_eq.mp (h w))

theorem plus_true (k : Fin (c.n+1)) (x : Sample) (hx : x.inside = true)
    (h : c.plus k x = true) (w : Weight) :
    w ∈ (x.chamber hx).plus c.z.turns ↔
      ∃ i, w = if i.val < k.val then c.weight i else (c.weight i).flip := by
  rw [Chamber.mem_plus, Sample.eval_turns, ← scale_int, scale_strictMono.injective.eq_iff]
  unfold plus at h
  rw [allWeights_true] at h
  simpa only [beq_iff_eq, anyFin_true, sameWeight_true]
    using! Bool.eq_iff_iff.mp (beq_iff_eq.mp (h w))

theorem wallLaw (d : Chamber → Option ℕ)
    (wall : ∀ w : Wall, WallLaw (fun k => d (w.sector k)))
    (x : Fin (c.n+1) → Sample) (hx : ∀ k, (x k).inside = true) (h : c.check x = true) :
    WallLaw (fun k => d ((x k).chamber (hx k))) := by
  simp only [check, axial, constant, moving, Bool.and_eq_true, Bool.or_eq_true,
    allFin_true, anyFin_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hz, hn⟩, ha⟩, hc⟩, hm⟩, hr⟩, hw⟩, hs⟩
  let w : Wall := {
    t := c.z.turns
    t_mem := c.z.mem_grid hz
    axis := c.axis
    n := c.n
    n_valid := hn
    weight := c.weight
    axial i := by
      rw [Sample.upper_turns]
      simpa only [beq_iff_eq] using ha i
    constant k hk := (hc k).resolve_left hk
    moving := hm
    roots := c.roots_true hr
    resonant := c.resonant_true hw
    sector k := (x k).chamber (hx k)
    incident k := Sample.mem_chamber (hx k) (hs k).1
    plus k := c.plus_true k (x k) (hx k) (hs k).2
  }
  exact wall w

end Crossing

/-! ## Soundness -/

def Vanishes (v : Option ℕ) : Prop := v ≠ none → v = some 0

theorem propagate {n} {v : Fin (n+1) → Option ℕ} (hw : WallLaw v)
    (i : Fin (n+1)) (h : ∀ j, j ≠ i → Vanishes (v j)) : Vanishes (v i) := by
  intro hi
  exact hw.2 i (fun j hj => h j hj (mt (hw.1 j i) hi)) hi

theorem Instruction.sound {m : ℕ}
    (d : Chamber → Option ℕ)
    (wall : ∀ w : Wall, WallLaw (fun k => d (w.sector k)))
    (initial : ∀ t ∈ inactive₂, ∀ c : Chamber, t ∈ c.cell → Vanishes (d c))
    (x : Fin m → Sample) (hx : ∀ j, (x j).inside = true)
    (i : Fin m) (inst : Instruction m)
    (h : Instruction.check x i inst = true)
    (earlier : ∀ j, j < i → Vanishes (d ((x j).chamber (hx j)))) :
    Vanishes (d ((x i).chamber (hx i))) := by
  cases inst with
  | leaf z =>
    simp only [Instruction.check, Bool.and_eq_true] at h
    exact initial z.turns (z.mem_inactive h.1) _ (Sample.mem_chamber _ h.2)
  | wall c k rows =>
    simp only [Instruction.check, Bool.and_eq_true, allFin_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, he⟩, h⟩
    exact propagate (c.wallLaw d wall _ (fun j => hx (rows j)) h) k
      (fun j hj => earlier _ ((he j).resolve_left hj))

theorem label_surjective {t : TorusAngles} (ht : t ∈ labels₃) :
    ∃ a b c d, t = (label a b c d).turns := by
  have hs (i : Fin 3) : ∃ a : Fin 2, t i.castSucc = scale (![4,12] a) := by
    rcases ht.1 i with h|h
    · exact ⟨0, h.trans (show _ = scale (4) by norm_num [scale])⟩
    · exact ⟨1, h.trans (show _ = scale (12) by norm_num [scale])⟩
  have hl : ∃ d : Fin 3, t 3 = scale (![-8,0,8] d) := by
    rcases ht.2 with h|h|h
    · exact ⟨0, h.trans (show _ = scale (-8) by norm_num [scale])⟩
    · exact ⟨1, h.trans (show _ = scale (0) by norm_num [scale])⟩
    · exact ⟨2, h.trans (show _ = scale (8) by norm_num [scale])⟩
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  obtain ⟨c, hc⟩ := hs 2
  obtain ⟨d, hd⟩ := hl
  refine ⟨a,b,c,d,?_⟩
  funext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem label_active : (label 0 0 0 1).turns = active₃ := by
  funext i
  have h : scale 4 = 1/6 := by norm_num [scale]
  fin_cases i
  · exact h
  · exact h
  · exact h
  · exact scale0

public theorem transport
    (d : Chamber → Option ℕ)
    (wall : ∀ w : Wall, WallLaw (fun k => d (w.sector k)))
    (initial : ∀ t ∈ inactive₂, ∀ c : Chamber, t ∈ c.cell → d c ≠ none → d c = some 0) :
    ∀ t ∈ labels₃, t ≠ active₃ →
      ∃ c : Chamber, t ∈ c.cell ∧ (d c ≠ none → d c = some 0) := by
  obtain ⟨L, h⟩ := certificate_ok
  simp only [WallTable.check, Bool.and_eq_true, allFin_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hi, hcheck⟩, hgoal⟩
  have vanish (i) : Vanishes (d ((L.sample i).chamber (hi i))) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      exact Instruction.sound d wall initial L.sample hi i _ (hcheck i) ih
  intro t ht ht'
  obtain ⟨a,b,c,e,rfl⟩ := label_surjective ht
  rcases hgoal a b c e with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩|hz
  · exact (ht' label_active).elim
  · exact ⟨_, Sample.mem_chamber _ hz, vanish _⟩

public theorem active_transfer :
    ∃ c : Chamber, active₂ ∈ c.cell ∧ active₃ ∈ c.cell := by
  let x : Sample := ⟨6,6,6,0⟩
  have he : x.turns = active₂ := by
    funext i
    fin_cases i
    · exact scale6
    · exact scale6
    · exact scale6
    · exact scale0
  have hx : x.inside = true := by dsimp [x]; decide +kernel
  have hi : x.incident (label 0 0 0 1) = true := by dsimp [x]; decide +kernel
  rw [← he, ← label_active]
  exact ⟨x.chamber hx, (x.chamber hx).openCell_subset (x.mem_open hx), Sample.mem_chamber hx hi⟩

end
end Yamabe.TorusCap.Chambers.Certificate

end OAI

namespace OAI

/-!
# Arithmetic transport
-/

namespace Yamabe.TorusCap.Chambers

/-- Transport vanishing (if defined) to all non-active end labels.
The finite wall certificate lives in the implementation. -/
public theorem transport
    (d : Chamber → Option ℕ)
    (wall : ∀ w : Wall, WallLaw (fun k => d (w.sector k)))
    (initial : ∀ t ∈ inactive₂, ∀ c : Chamber, t ∈ c.cell → d c ≠ none → d c = some 0) :
    ∀ t ∈ labels₃, t ≠ active₃ →
      ∃ c : Chamber, t ∈ c.cell ∧ (d c ≠ none → d c = some 0) :=
  Certificate.transport d wall initial

/-- Transport between active labels within a single chamber. -/
public theorem active_transfer :
    ∃ c : Chamber, active₂ ∈ c.cell ∧ active₃ ∈ c.cell :=
  Certificate.active_transfer

end Yamabe.TorusCap.Chambers

end OAI
