module

public import OAI.Yamabe.TorusCap.Chambers.Wall
public import OAI.Yamabe.TorusCap.Chambers.Labels
import OAI.Yamabe.TorusCap.Chambers.Chamber
import OAI.Yamabe.Monopole.CharacterIdentities

/-!
A chamber comparison follows from the integer bounds for its sample, the wall crossing and
previously established vanishing degrees.
-/

namespace OAI

@[expose] public section

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

/-! ## Small loops -/

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f
def anyFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).any f

def allWeights (f : Weight → Bool) : Bool :=
  (allFin fun a => allFin fun b => allFin fun c => f (.inl (a, b, c))) &&
  (allFin fun a => allFin fun b => allFin fun c => f (.inr (a, b, c)))

/-! ## Point checks

Samples encode points in units of 1/24 turn. `inside` checks for an
interior sample, specifying a chamber by its floors. `incident` checks
membership of a point in such a closed chamber. `initial` checks for
an old inactive label.
-/

structure Sample where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Sample

def coord (x : Sample) : Fin 4 → ℤ := ![x.a, x.b, x.c, x.d]

def numerator : Sample → Weight → ℤ
  | ⟨a, b, c, d⟩, w => w.coeff 0 * a + w.coeff 1 * b + w.coeff 2 * c + w.coeff 3 * d

def floors (x : Sample) (w : Weight) : ℤ := x.numerator w / 24

def inside (x : Sample) : Bool :=
  (allFin fun i : Fin 3 => 0 < x.coord i.castSucc && x.coord i.castSucc < 12) &&
  (-24 < x.d && x.d < 24) &&
  allWeights (fun w => x.numerator w % 24 != 0)

def valid (x : Sample) : Bool :=
  (allFin fun i : Fin 3 => 0 ≤ x.coord i.castSucc && x.coord i.castSucc ≤ 12) &&
  (-24 ≤ x.d && x.d ≤ 24)

/-- Incidence only needs the lower test at each weight:
the upper test is equivalent to the lower one for the opposite weight. -/
def incident (x z : Sample) : Bool :=
  z.valid && allWeights (fun w => 24 * x.floors w ≤ z.numerator w)

def onGrid (x : Sample) : Bool := x.valid && allFin (fun i => x.coord i % 2 == 0)

def initial (x : Sample) : Bool :=
  x.onGrid &&
  (anyFin fun i : Fin 3 => x.coord i.castSucc != 6) &&
  allWeights (fun w => x.numerator w % 12 == 6)

end Sample

/-! ## Wall checks

A `Crossing` together with a chamber (interior sample) per cut index
is supposed to encode a `Wall`. Verify exactly the conditions from that
structure.
-/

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

/-- Check the plus pattern on the weight string and its opposite;
this suffices by the resonance check. -/
def Crossing.plus (c : Crossing) (k : Fin (c.n + 1)) (x : Sample) : Bool :=
  let test := fun w => c.z.numerator w == 24 * x.floors w
  allFin fun i =>
    let w := c.weight i
    (test w == decide (i.val < k.val)) && (test w.flip == decide (¬ i.val < k.val))

def Crossing.check (c : Crossing) (x : Fin (c.n + 1) → Sample) : Bool :=
  c.z.onGrid && (c.n == 2 || c.n == 3) && c.axial && c.constant && c.moving &&
  c.roots && c.resonant && allFin (fun k => (x k).incident c.z && c.plus k (x k))

/-! ## Ledger instruction -/

inductive Instruction (m : ℕ)
  | leaf (z : Sample)
  | wall (c : Crossing) (k : Fin (c.n + 1)) (rows : Fin (c.n + 1) → Fin m)

def Instruction.check {m : ℕ} (x : Fin m → Sample) (i : Fin m) : Instruction m → Bool
  | .leaf z => z.initial && (x i).incident z
  | .wall c k rows =>
      rows k == i &&
      (allFin fun j => j == k || rows j < i) &&
      c.check (fun j => x (rows j))

/-! ## Boolean equivalences -/

noncomputable section

theorem allFin_true {n} (f : Fin n → Bool) : allFin f = true ↔ ∀ i, f i = true := by
  simp [allFin]

theorem anyFin_true {n} (f : Fin n → Bool) : anyFin f = true ↔ ∃ i, f i = true := by
  simp [anyFin]

theorem allWeights_true (f : Weight → Bool) :
    allWeights f = true ↔ ∀ w, f w = true := by
  simp only [allWeights, Bool.and_eq_true, allFin_true]
  constructor
  · rintro ⟨h₁, h₂⟩ (⟨a, b, c⟩ | ⟨a, b, c⟩)
    · exact h₁ a b c
    · exact h₂ a b c
  · intro h
    exact ⟨fun _ _ _ => h _, fun _ _ _ => h _⟩

theorem sameWeight_true (w v : Weight) : sameWeight w v = true ↔ w = v := by
  cases w <;> cases v <;> simp [sameWeight]

/-! ## Samples to real chambers -/

theorem cell_of_lower {t : TorusAngles} (c : Chamber) (ht : t ∈ alcove)
    (h : ∀ w : Weight, c.floor w ≤ w.eval t) :
    t ∈ c.cell := by
  refine ⟨ht, fun w => ⟨h w, ?_⟩⟩
  obtain ⟨u, hu⟩ := c.inhabited_cell
  have hm := (hu.2 w.flip).2
  have he := h w.flip
  rw [Weight.eval_flip, neg_apply] at hm he
  have h₂ : (-2 : ℝ) < c.floor w + (c.floor w.flip : ℝ) := by
    linarith only [(hu.2 w).2, hm]
  have h₂' : -2 < c.floor w + c.floor w.flip := by exact_mod_cast h₂
  have h₁ : (-1 : ℝ) ≤ c.floor w + (c.floor w.flip : ℝ) := by
    exact_mod_cast (show -1 ≤ c.floor w + c.floor w.flip by omega)
  linarith only [h₁, he]

def scale (x : ℤ) : ℝ := x / 24

theorem scale_strictMono : StrictMono scale :=
  fun _ _ h => (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 24)).2 (by exact_mod_cast h)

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
theorem scale6 : scale 6 = 1 / 4 := by norm_num [scale]
theorem scale12 : scale 12 = 1 / 2 := by norm_num [scale]
theorem scale24 : scale 24 = 1 := by norm_num [scale]
theorem scaleNeg24 : scale (-24) = -1 := by norm_num [scale]

namespace Sample

def turns (x : Sample) : TorusAngles := fun i => scale (x.coord i)

theorem eval_turns (x : Sample) (w : Weight) :
    w.eval x.turns = scale (x.numerator w) := by
  cases x
  simp [Weight.eval, TorusAngles.pairing, Fin.sum_univ_four, turns, coord, numerator, scale]
  ring

theorem mem_open (x : Sample) (hx : x.inside = true) : x.turns ∈ openCell x.floors := by
  simp only [inside, Bool.and_eq_true, allFin_true, allWeights_true, decide_eq_true_eq] at hx
  refine ⟨⟨fun i => ?_, ?_⟩, fun w => ?_⟩
  · simpa only [scale0, scale12] using! scale_Ioo (hx.1.1 i)
  · simpa only [scale24, scaleNeg24] using! scale_Ioo hx.1.2
  · rw [eval_turns]
    have hn := bne_iff_ne.mp (hx.2 w)
    have hs : 24 * x.floors w < x.numerator w ∧ x.numerator w < 24 * (x.floors w + 1) := by
      unfold floors
      omega
    simpa only [scale_int, Int.cast_add, Int.cast_one] using scale_Ioo hs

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
  refine cell_of_lower _ (z.mem_alcove h.1) (fun w => ?_)
  rw [eval_turns, ← scale_int]
  exact scale_strictMono.monotone (h.2 w)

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

theorem plus_true (k : Fin (c.n + 1)) (x : Sample) (hx : x.inside = true)
    (hr : c.resonant = true) (h : c.plus k x = true) (w : Weight) :
    w ∈ (x.chamber hx).plus c.z.turns ↔
      ∃ i, w = if i.val < k.val then c.weight i else (c.weight i).flip := by
  have he (u : Weight) :
      (c.z.numerator u == 24 * x.floors u) = true ↔
        u.eval c.z.turns = x.floors u := by
    rw [beq_iff_eq, Sample.eval_turns, ← scale_int, scale_strictMono.injective.eq_iff]
  simp only [plus, allFin_true, Bool.and_eq_true] at h
  have hslot (i : Fin c.n) :
      ((c.weight i).eval c.z.turns = x.floors (c.weight i) ↔ i.val < k.val) ∧
      ((c.weight i).flip.eval c.z.turns = x.floors (c.weight i).flip ↔ ¬ i.val < k.val) := by
    rw [← he, ← he, beq_iff_eq.mp (h i).1, beq_iff_eq.mp (h i).2]
    simp
  rw [Chamber.mem_plus]
  change w.eval _ = x.floors w ↔ _
  constructor
  · intro hw
    obtain ⟨i, rfl | rfl⟩ := (c.resonant_true hr w).mp ⟨_, hw⟩
    · exact ⟨i, (ite_eq_left ((hslot i).1.mp hw)).symm⟩
    · exact ⟨i, (ite_eq_right ((hslot i).2.mp hw)).symm⟩
  · rintro ⟨i, rfl⟩
    split_ifs with hi
    · exact (hslot i).1.mpr hi
    · exact (hslot i).2.mpr hi

theorem wallLaw (d : Chamber → ℤ)
    (wall : ∀ w : Wall, WallLaw w (fun k => d (w.sector k)))
    (x : Fin (c.n + 1) → Sample) (hx : ∀ k, (x k).inside = true) (h : c.check x = true) :
    let v := fun k => d ((x k).chamber (hx k))
    (∀ i, (∀ j, j ≠ i → v j = 0) → v i = 0) ∧
    (c.axis = 2 → c.n = 2 → v 0 + v 2 = 2 * v 1) := by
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
    plus k := c.plus_true k (x k) (hx k) hw (hs k).2
  }
  exact ⟨(wall w).1, fun ha hn => (wall w).2 ⟨ha, hn⟩⟩

end Crossing

/-! ## Row soundness -/

def SatisfiesComparisons (d : Chamber → ℤ) : Prop :=
  (∀ w : Wall, WallLaw w (fun i => d (w.sector i))) ∧
  (∀ t ∈ inactive₂, ∀ c : Chamber, t ∈ c.cell → d c = 0)

theorem Instruction.sound {m : ℕ} {d : Chamber → ℤ}
    (hd : SatisfiesComparisons d) (x : Fin m → Sample) (hx : ∀ j, (x j).inside = true)
    (i : Fin m) (inst : Instruction m)
    (h : Instruction.check x i inst = true)
    (earlier : ∀ j, j < i → d ((x j).chamber (hx j)) = 0) :
    d ((x i).chamber (hx i)) = 0 := by
  cases inst with
  | leaf z =>
    simp only [Instruction.check, Bool.and_eq_true] at h
    exact hd.2 z.turns (z.mem_inactive h.1) _ (Sample.mem_chamber _ h.2)
  | wall c k rows =>
    simp only [Instruction.check, Bool.and_eq_true, allFin_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, he⟩, h⟩
    exact (c.wallLaw d hd.1 _ (fun j => hx (rows j)) h).1 k
      (fun j hj => earlier _ ((he j).resolve_left hj))

end
end Yamabe.TorusCap.Chambers.Certificate

end

end OAI
