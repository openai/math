module

public import OAI.NumberTheory.Transcendence.Compiler.Recipe.Defs

/-!
# The fixed recipe

We realize the good gate (subtract the decoded point on the
first block of memory, swap the second with the state).
The command sequence, including all probe choices, depends only
on the finite index sets. Only the scalar settings depend on the
decoders; their magnitudes are controlled.

Linear decoded reads and writes are sums of scalar multiples of
the probe actions. We realize a nonzero coefficient by scaling
the single memory register participating and scaling back. To keep
the command sequence fixed even for zero coefficients/avoid large
inverses for tiny coefficients, split *each* coefficient into
a sum of two well-scaled coefficients.

These operations then implement the good gate by a simultaneous
subtraction, addition and signed read (the three elementary
operations for a swap).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Cmd

variable {M R W H : Type} {K : Type*} [Semiring K]
  (r : R → (H → K) → K) (w : W → H → K)

public theorem exec_congr
    {c c' : ℕ → Cmd M R W} {a a' : ℕ → K} {n : ℕ}
    (hc : ∀ i < n, c i = c' i) (ha : ∀ i < n, a i = a' i)
    (y : H → K) (m : M → K) :
    exec c r w a n y m = exec c' r w a' n y m := by
  induction n generalizing y m with
  | zero => rw [exec, exec]
  | succ n ih =>
    rw [exec, exec, hc n (by omega), ha n (by omega)]
    exact ih (fun i hi => hc i (by omega)) (fun i hi => ha i (by omega)) _ _

def join {α : Type*} (n : ℕ) (f g : ℕ → α) (i : ℕ) : α :=
  if i < n then f i else g (i-n)

theorem exec_join (c c' : ℕ → Cmd M R W) (a a' : ℕ → K)
    (n l : ℕ) (y : H → K) (m : M → K) :
    exec (join n c c') r w (join n a a') (n+l) y m =
      (let z := exec c' r w a' l y m; exec c r w a n z.1 z.2) := by
  induction l generalizing y m with
  | zero =>
    rw [Nat.add_zero, exec]
    exact exec_congr _ _ (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_left hi) _ _
  | succ l ih =>
    have e : ¬ n+l < n := by omega
    rw [← Nat.add_assoc, exec, ih, exec]
    simp [join, e]

end Cmd

namespace Recipe

open Classical
open Fintype (card)

structure Shape where
  B : Type
  H : Type
  R : Type
  W : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finR : Fintype R]
  [finW : Fintype W]
  nonempty : Nonempty B

attribute [instance] Shape.finB Shape.finH Shape.finR Shape.finW

abbrev Shape.M (s : Shape) := s.B ⊕ s.H

structure Knobs (s : Shape) where
  Lr : Matrix s.M s.R ℂ
  d : s.M → ℂ
  Lw : Matrix s.H s.W ℂ
  E : ℝ
  one : 1 ≤ E
  reader : ∀ i j, ‖Lr i j‖ ≤ E
  shift : ∀ i, ‖d i‖ ≤ E
  writer : ∀ i j, ‖Lw i j‖ ≤ E

structure Scenario {s : Shape} (k : Knobs s) where
  r : s.R → (s.H → ℂ) → ℂ
  w : s.W → s.H → ℂ
  z : s.B → ℂ
  readOK : DecodesRead k.Lr k.d r z
  writeOK : DecodesWrite k.Lw w

abbrev Goal (s : Shape) :=
  (k : Knobs s) → Scenario k → (s.H → ℂ) → (s.M → ℂ) → (s.H → ℂ) × (s.M → ℂ)

/-- Implement a specified operation with a fixed sequence of n
commands and a permissible knob setting. -/
def Can (s : Shape) (n : ℕ) (g : Goal s) : Prop :=
  ∃ c : ℕ → Cmd s.M s.R s.W,
    ∀ k : Knobs s, ∃ a : ℕ → ℂ,
      (∀ i, ‖a i‖ ≤ 2 * k.E) ∧
      (∀ i, (c i).Station → a i = 1) ∧
      ∀ (p : Scenario k) y m, Cmd.exec c p.r p.w a n y m = g k p y m

variable {s : Shape}

theorem Knobs.two (k : Knobs s) : 1 ≤ 2 * k.E := by linarith only [k.one]

namespace Can

theorem congr {g g' : Goal s} {n : ℕ} (h : Can s n g)
    (e : ∀ k p y m, g k p y m = g' k p y m) :
    Can s n g' :=
  (show g = g' by funext k p y m; exact e k p y m) ▸ h

theorem idle (s : Shape) : Can s 0 (fun _ _ y m => (y,m)) := by
  obtain ⟨b⟩ := s.nonempty
  exact ⟨fun _ => .scale (.inl b), fun k =>
    ⟨fun _ => 1, fun _ => (norm_one).le.trans k.two, fun _ _ => rfl,
      fun _ _ _ => by rw [Cmd.exec]⟩⟩

/-- Sequence in action order. -/
theorem seq {g g' : Goal s} {n n' : ℕ} (h : Can s n g) (h' : Can s n' g') :
    Can s (n+n') (fun k p y m => g' k p (g k p y m).1 (g k p y m).2) := by
  rw [Nat.add_comm]
  obtain ⟨c,h⟩ := h
  obtain ⟨c',h'⟩ := h'
  refine ⟨Cmd.join n' c' c, fun k => ?_⟩
  obtain ⟨a,b,d,e⟩ := h k
  obtain ⟨a',b',d',e'⟩ := h' k
  refine ⟨Cmd.join n' a' a, fun i => ?_, fun i => ?_, fun p y m => ?_⟩
  · unfold Cmd.join; split
    · exact b' _
    · exact b _
  · unfold Cmd.join; split
    · exact d' _
    · exact d _
  · rw [Cmd.exec_join, e]
    exact e' p _ _

theorem single (c : Cmd s.M s.R s.W) {a : Knobs s → ℂ}
    (b : ∀ k, ‖a k‖ ≤ 2 * k.E) (d : ∀ k, c.Station → a k = 1) :
    Can s 1 (fun k p => c.act p.r p.w (a k)) :=
  ⟨fun _ => c, fun k => ⟨fun _ => a k, fun _ => b k, fun _ => d k, by simp [Cmd.exec]⟩⟩

theorem probe (c : Cmd s.M s.R s.W) :
    Can s 1 (fun _ p => c.act p.r p.w 1) :=
  single c (fun k => norm_one.le.trans k.two) (fun _ _ => rfl)

theorem scale (j : s.M) {a : Knobs s → ℂ} (b : ∀ k, ‖a k‖ ≤ 2 * k.E) :
    Can s 1 (fun k p => (Cmd.scale j).act p.r p.w (a k)) :=
  single _ b (fun _ h => h.elim)

end Can

/-! ## Split coefficients -/

structure Safe (a : Knobs s → ℂ) : Prop where
  low : ∀ k, 1 ≤ ‖a k‖
  high : ∀ k, ‖a k‖ ≤ 2*k.E

theorem Safe.inverse {a : Knobs s → ℂ} (h : Safe a) (k) :
    ‖(a k)⁻¹‖ ≤ 2*k.E := by
  rw [norm_inv]
  exact (inv_le_one_of_one_le₀ (h.low k)).trans k.two

theorem Safe.nonzero {a : Knobs s → ℂ} (h : Safe a) (k) : a k ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (h.low k))

theorem split_sign (u : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ 1 ≤ ‖u - v‖ := by
  by_cases h : 1 ≤ ‖u - 1‖
  · exact ⟨1,norm_one,h⟩
  · refine ⟨-1, by simp, ?_⟩
    have := norm_sub_le (u - -1) (u - 1)
    rw [show u - -1 - (u - 1) = 2 by ring, Complex.norm_ofNat] at this
    linarith

theorem split_weight {a : Knobs s → ℂ} (h : ∀ k, ‖a k‖ ≤ k.E) :
    ∃ b c, Safe b ∧ Safe c ∧ ∀ k, a k = b k + c k := by
  choose b unit low using fun k => split_sign (a k)
  exact ⟨b, fun k => a k - b k,
    ⟨fun k => (unit k).ge, fun k => (unit k).le.trans k.two⟩,
    ⟨low, fun k => (norm_sub_le ..).trans (by linarith only [h k, unit k, k.one])⟩,
    fun k => (add_sub_cancel (b k) (a k)).symm⟩

/-! ## Weighted probe actions -/

namespace Can

variable {a : Knobs s → ℂ}

theorem read_one (j : s.M) (i : s.R) (h : Safe a) :
    Can s 3 (fun k p => (Cmd.read j i).act p.r p.w (a k)) := by
  refine (((scale j (a := fun k => (a k)⁻¹) h.inverse).seq
    (probe (.read j i))).seq (scale j h.high)).congr ?_
  intro k p y m
  refine Prod.ext rfl (funext fun l => ?_)
  by_cases e : l = j <;> simp [Cmd.act, e, mul_add, h.nonzero]

theorem write_one (j : s.M) (i : s.W) (h : Safe a) :
    Can s 3 (fun k p => (Cmd.write j i).act p.r p.w (a k)) := by
  refine (((scale j h.high).seq (probe (.write j i))).seq
    (scale j (a := fun k => (a k)⁻¹) h.inverse)).congr ?_
  intro k p y m
  refine Prod.ext ?_ (funext fun l => ?_)
  · simp [Cmd.act]
  · by_cases e : l = j <;> simp [Cmd.act, e, h.nonzero]

theorem read (j : s.M) (i : s.R) (h : ∀ k, ‖a k‖ ≤ k.E) :
    Can s 6 (fun k p => (Cmd.read j i).act p.r p.w (a k)) := by
  obtain ⟨b,c,hb,hc,e⟩ := split_weight h
  refine ((read_one j i hb).seq (read_one j i hc)).congr ?_
  intro k p y m
  refine Prod.ext rfl (funext fun l => ?_)
  by_cases el : l = j <;> simp [Cmd.act, el, e, add_mul, add_assoc]

theorem write (j : s.M) (i : s.W) (h : ∀ k, ‖a k‖ ≤ k.E) :
    Can s 6 (fun k p => (Cmd.write j i).act p.r p.w (a k)) := by
  obtain ⟨b,c,hb,hc,e⟩ := split_weight h
  refine ((write_one j i hb).seq (write_one j i hc)).congr ?_
  intro k p y m
  simp [Cmd.act, e, add_mul, add_assoc]

/-! ## Decoded read pass -/

theorem read_sum (j : s.M) {d : ℂ} (hd : ‖d‖ ≤ 1) (I : Finset s.R) :
    Can s (I.card * 6) (fun k p y m =>
      (y, fun l =>
        if l = j then m l + d * (∑ i ∈ I, k.Lr j i * p.r i y)
        else m l)) := by
  induction I using Finset.induction_on with
  | empty => simpa using idle s
  | @insert i I hi ih =>
    have b (k : Knobs s) : ‖d * k.Lr j i‖ ≤ k.E := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (k.reader j i)
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ((read j i (a := fun k => d * k.Lr j i) b).seq ih).congr ?_
    intro k p y m
    refine Prod.ext rfl (funext fun l => ?_)
    by_cases el : l = j <;> simp [Cmd.act, el, hi, mul_add, mul_assoc, add_assoc]

theorem decoded_read (j : s.M) {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    Can s (1 + card s.R * 6 + 1) (fun _ p y m =>
      (y, fun l => if l = j then c * m j + d * Sum.elim p.z y j else m l)) := by
  have C := scale j (a := fun _ => c) (fun k => hc.trans k.two)
  have b (k : Knobs s) : ‖d * k.d j‖ ≤ 2 * k.E := by
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hd).trans (k.shift j)).trans
      (by linarith only [k.one])
  have D := single (Cmd.shift j) (a := fun k => d * k.d j) b (fun _ h => h.elim)
  have R := read_sum j hd Finset.univ
  rw [Finset.card_univ] at R
  refine ((C.seq R).seq D).congr ?_
  intro k p y m
  have e : Sum.elim p.z y j = (∑ i, k.Lr j i * p.r i y) + k.d j :=
    congrFun (p.readOK y).symm j
  refine Prod.ext rfl (funext fun l => ?_)
  by_cases el : l = j <;> simp [Cmd.act, el, e, mul_add, add_assoc]

theorem pass (c d : s.M → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1) (hd : ∀ j, ‖d j‖ ≤ 1) :
    Can s (card s.M * (1 + card s.R * 6 + 1)) (fun _ p y m =>
      (y, fun j => c j * m j + d j * Sum.elim p.z y j)) := by
  suffices ∀ J : Finset s.M, Can s (J.card * (1 + card s.R * 6 + 1))
      (fun _ p y m =>
        (y, fun j => if j ∈ J then c j * m j + d j * Sum.elim p.z y j else m j))
    from by simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using idle s
  | @insert j J hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul]
    refine (ih.seq (decoded_read j (hc j) (hd j))).congr ?_
    intro k p y m
    refine Prod.ext rfl (funext fun l => ?_)
    by_cases el : l = j <;> simp [el, hj]

/-! ## Decoded write pass -/

theorem write_sum (j : s.H) (I : Finset s.W) :
    Can s (I.card * 6) (fun k p y m =>
      (fun l => y l + m (.inr j) * (∑ i ∈ I, k.Lw j i * p.w i l), m)) := by
  induction I using Finset.induction_on with
  | empty => simpa using idle s
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ((write (.inr j) i (a := fun k => k.Lw j i)
      (fun k => k.writer j i)).seq ih).congr ?_
    intro k p y m
    refine Prod.ext (funext fun l => ?_) rfl
    simp [Cmd.act, hi]
    ring

theorem add_write (s : Shape) :
    Can s (card s.H * (card s.W * 6)) (fun _ _ y m =>
      (fun l => y l + m (.inr l), m)) := by
  suffices ∀ J : Finset s.H, Can s (J.card * (card s.W * 6))
      (fun _ _ y m =>
        (fun l => if l ∈ J then y l + m (.inr l) else y l, m))
    from by simpa using this Finset.univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using idle s
  | @insert j J hj ih =>
    have W := write_sum j Finset.univ
    rw [Finset.card_univ] at W
    rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul]
    refine (ih.seq W).congr ?_
    intro k p y m
    refine Prod.ext (funext fun l => ?_) rfl
    by_cases el : l = j <;> simp [p.writeOK j, el, hj]

/-! ## Combine -/

def count (s : Shape) :=
  card s.M * (1 + card s.R * 6 + 1) + card s.H * (card s.W * 6) +
  card s.M * (1 + card s.R * 6 + 1)

theorem run (s : Shape) :
    Can s (count s) (fun _ p y m =>
      (m ∘ Sum.inr, Sum.elim (m ∘ Sum.inl - p.z) y)) := by
  -- (y; x,t) → (y; x-z,t-y) → (t; x-z,t-y) → (t; x-z,y)
  have first := pass (s := s) (fun _ => 1) (fun _ => -1) (by simp) (by simp)
  have last := pass (s := s) (Sum.elim (fun _ => 1) (fun _ => -1))
    (Sum.elim (fun _ => 0) (fun _ => 1))
    (by rintro (_|_) <;> simp) (by rintro (_|_) <;> simp)
  refine ((first.seq (add_write s)).seq last).congr ?_
  intro k p y m
  refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
  · simp
  · cases j <;> simp
    ring

theorem small (s : Shape) :
    count s ≤ 100 * (card s.B + card s.H) * (card s.R + card s.W + 1) := by
  unfold count Shape.M
  rw [Fintype.card_sum]
  ring_nf
  omega

end Can

theorem make (s : Shape) : Nonempty (Recipe s.B s.H s.R s.W) := by
  obtain ⟨c,h⟩ := Can.run s
  refine ⟨⟨_, c, Can.small s, ?_⟩⟩
  intro Lr d Lw E hE hr hd hw
  obtain ⟨a,b,f,act⟩ := h ⟨Lr,d,Lw,E,hE,hr,hd,hw⟩
  exact ⟨a,b,f, fun r w z read write y x t =>
    act ⟨r,w,z,read,write⟩ y (Sum.elim x t)⟩

end Recipe

public theorem HasRecipes.assemblyStep : HasRecipes where
  make B H R W _ _ _ _ ne := Recipe.make ⟨B,H,R,W,ne⟩

end OAI.NumberTheory.Transcendence.Compiler
