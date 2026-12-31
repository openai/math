module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Wobble
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Headroom

/-!
# Finger and key placement

Where the sample depths sit relative to the switch depths.
Probe pricing relative to a reference (in gauge units).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Mesh Rates Real FieldSetup

variable {x : Chip} {m : Micro} {u : ℝ}

lemma wobble_pos (m : Micro) (hu : 0 < u) : 0 < wobble m u := by unfold wobble; positivity

namespace Organ

variable (o : Organ x m) (u f : ℝ)

/-- Target depth interval for a sample. -/
def finger (k : Fin (o.n+1)) : Set ℝ :=
  let lo := u*f + (8*k.val)*wobble m u
  Set.Icc lo (lo+wobble m u)

def key (j : Fin o.n) : ℝ :=
  u*f + (8*j.val+4)*wobble m u

variable {o u f}

lemma finger_near (hu : 0 < u)
    {k d} (hd : d ∈ o.finger u f k) :
    u*f ≤ d ∧ d ≤ u*f + u/m.M := by
  have g : (k.val:ℝ) ≤ o.n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have w := wobble_pos m hu
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans hd.1,hd.2.trans ?_⟩
  rw [add_assoc]
  gcongr
  growth unfold [wobble] [o.hm,hu,g,o.n_bounds]

lemma key_near (hu : 0 < u) (j : Fin o.n) :
    u*f ≤ o.key u f j ∧ o.key u f j ≤ u*f + u/m.M := by

  have g : (j.val:ℝ) ≤ o.n := by exact_mod_cast j.isLt.le
  unfold key
  have w := wobble_pos m hu
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  gcongr
  growth unfold [wobble] [o.hm,hu,g,o.n_bounds]

lemma key_before (hu : 0 < u) {j : Fin o.n} {k d} (hd : d ∈ o.finger u f k)
    (h : j.val < k.val) :
    o.key u f j + 2 * wobble m u ≤ d := by
  have w := wobble_pos m hu
  unfold key
  refine le_trans ?_ hd.1
  rw [add_assoc, ← add_mul]
  gcongr
  have : (j.val:ℝ) + 1 ≤ k.val := by exact_mod_cast h
  linarith

lemma key_after (hu : 0 < u) {j : Fin o.n} {k d} (hd : d ∈ o.finger u f k)
    (h : k.val ≤ j.val) :
    d ≤ o.key u f j - 2 * wobble m u := by
  have w := wobble_pos m hu
  unfold key
  refine hd.2.trans ?_
  grw [h]
  linarith

variable (o) (I : Type)

/-- Counts at all axes. -/
abbrev equivCounts : I → ℕ := fun _ => o.n

abbrev Keys := Index (o.equivCounts I)

variable {I}

/-- Depth specification at every coordinate. -/
def Press (u : ℝ) (f : I → ℝ) (k : o.Keys I) (d : I → ℝ) :=
  ∀ i, d i ∈ o.finger u (f i) (k i)

end Organ

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color}

namespace Show

variable (A : Show q s t m u)

abbrev pipe (i) := A.band i 0 (reed m)

lemma reed_spread : reed m ∈ Set.Ioc 0 (spread A.B A.g A.width) := by
  refine ⟨reed_pos m, le_min ?_ ?_⟩ <;> growth unfold [reed] [A.hw,A.hg,A.hb,A.hm]

lemma reed_ok : reed m ∈ Set.Ioc 0 A.width :=
  ⟨reed_pos m,A.reed_spread.2.trans (min_le_left ..)⟩

variable (i : S.clock.Osc)

lemma pipe_width : (A.pipe i).width = clock S.clock t i * reed m := by
  rw [request_width,request_lo,neg_zero,exp_zero,mul_one]

lemma pipe_power : (A.pipe i).power =
    clock S.clock t i ^ 2 * reed m * (1+reed m/2) := by
  rw [request_power,request_lo,neg_zero,exp_zero,mul_one]

lemma pipe_thin : (A.pipe i).width ≤ 1 := by
  rw [pipe_width]
  growth unfold [reed] [A.hm,A.hb,A.tick i]

variable {A} {o : Organ x m} {f : S.clock.Osc → ℝ}

lemma plays (hf : u • f ∈ A.rows) (j : Fin o.n) :
    Ticket.Plays o (A.pipe i) u (o.key u (f i) j) := by
  have w := wobble_pos m A.hu
  have h := Organ.key_near (f := f i) A.hu j
  have h₀ : 0 ≤ u * f i := row_nonneg hf i
  have hi : u * f i ≤ _ := row_le hf i
  have : u/m.M + 2 * wobble m u ≤ u * A.g / 4 := by
    growth unfold [wobble] [A.hm,A.hg,A.hu]
  have hk : 0 ≤ o.key u (f i) j := h₀.trans h.1
  have hr : o.key u (f i) j + 2 * wobble m u ≤ A.room i := by
    unfold room; linarith
  refine ⟨A.hu, A.fits i _ A.reed_spread ⟨by positivity,by linarith⟩ ⟨hk,by linarith⟩,
    A.fits i _ A.reed_spread ⟨le_rfl,(A.room_pos i).le⟩ ⟨by positivity,hr⟩,?_,?_⟩
  · rw [pipe_power]
    growth unfold [reed] [A.hm,A.hb,A.tick i]
  · rw [pipe_power,pipe_width]
    have := reed_pos m
    linear_combination (clock S.clock t i ^ 2 * reed m) * o.secant

end Show

namespace Ticket

variable {A : Type*} [Zero A] [MetricSpace A] {J : Pin} (T : Ticket m u J A)

def intercept (f : ℝ) := T.base * J.cap + J.width * (wobble m u + u*f)

lemma bill_near (hu : 0 < u) {d z f e : ℝ}
    (hd : u*e ≤ d ∧ d ≤ u*e + u/m.M)
    (hz : u*f ≤ z ∧ z ≤ u*f + u/m.M)
    (hw : J.width ≤ 1) (exact : Prop) :
    Price exact (u/m.M) (T.intercept f + u * (J.width * min (e-f) 0))
      (J.bill T.base d (flat J z (wobble m u))) := by
  unfold intercept bill flat
  dsimp only
  rw [show z + wobble m u = wobble m u + z by ring, min_add_add_left]
  have hl : min (u*e) (u*f) ≤ min d z := min_le_min hd.1 hz.1
  have hr : min d z ≤ min (u*e) (u*f) + u/m.M := by
    rw [← min_add_add_right]
    exact min_le_min hd.2 hz.2
  have eq : min (u*e) (u*f) = u * min (e-f) 0 + u*f := by
    rw [← mul_add,← min_add_add_right,sub_add_cancel,zero_add,mul_min_of_nonneg _ _ hu.le]
  rw [eq] at hl hr
  have w := T.op.width_pos
  have d0 : 0 ≤ u / m.M := by positivity
  constructor
  · linear_combination J.width * hl + d0
  · intro
    linear_combination J.width * hr + (u/m.M) * hw

variable {B : Show q s t m u} {f : S.clock.Osc → ℝ} {i : S.clock.Osc}

lemma intercept_le (T : Ticket m u (B.pipe i) A) (hf : u • f ∈ B.rows) :
    T.intercept (f i) ≤ u * m.lg^110 := by
  have hc : (B.pipe i).cap ≤ u*m.lg := B.cap_le i le_rfl _
  have hz : 0 ≤ u*f i := Show.row_nonneg hf i
  have hh : u*f i ≤ u*B.B + u*B.g/2 :=
    (Show.row_le hf i).trans (add_le_add_left (B.hz i).2 _)
  growth unfold [intercept,wobble] [B.hu,B.hm,B.hg,B.hb,hc,hz,hh,
    T.op.cap_pos,T.le,T.op.width_pos,B.pipe_thin i]

end Ticket

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
