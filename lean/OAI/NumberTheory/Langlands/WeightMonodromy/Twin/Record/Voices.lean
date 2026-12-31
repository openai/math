module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Print
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Seats
public import OAI.NumberTheory.Langlands.Panel.Session.Register

/-! Voices in a recording session. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record

open Geometry.Langlands LinearAlgebra.Langlands
open Panel Session Vertical _root_.Filter
open scoped Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

/-- An array of side layouts indexed by a label. -/
abbrev Grid := AbsGal F → R.S.Layouts R.Slot

def low : R.Grid := fun g i => (R.scene i).low g

def high (v : FinPlace F) (y : ℕ → ℝ) : R.Grid :=
  fun g i => ((R.scene i).high v (y i) g).layout

lemma tiny : Tendsto (fun i => err (R.n i)) U.f (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp R.large))))

lemma clean_low (g) : R.S.Clean (R.low g) :=
  Clean.of_rate R.tiny (.of_forall fun i => (R.scene i).low_defect g)

lemma clean_high (v y g) : R.S.Clean (R.high v y g) := R.S.clean_split _

abbrev tile (o : Cut) (i : ℕ) := A.tile o (R.n i)

def L (o : Cut) (b : Bool) : R.S.Flag := (R.reg b).pref (R.tile o)
def J (o : Cut) (b : Bool) : R.S.Flag := (R.reg b).prefNeg (R.tile o)

def xRead (o : Cut) (g : AbsGal F) (i) (a : R.Slot i) :=
  (R.tile o i).erase Unit (R.xvec g i a)

def yRead (o : Cut) (g : AbsGal F) (i) (a : R.Slot i) :=
  (R.tile o i).peek Unit (R.yvec g i a)

def xCell (o : Cut) (b : Bool) (g : AbsGal F) (i) (a : R.Slot i) :=
  ((R.reg b).e i).put (R.xRead o g i a).negPoint

def yCell (o : Cut) (b : Bool) (g : AbsGal F) (i) (a : R.Slot i) :=
  ((R.reg b).e i).put (R.yRead o g i a).point

lemma calm_x (o b g) : R.S.Calm (R.xCell o b g) := (R.reg b).calm_negPoint
lemma calm_y (o b g) : R.S.Calm (R.yCell o b g) := (R.reg b).calm_point

def x (o : Cut) (b : Bool) (g : AbsGal F) :=
  R.S.eval (R.low g) (R.xCell o b g)

def y (o : Cut) (b : Bool) (P : R.Grid) (g : AbsGal F) :=
  R.S.eval (P g) (R.yCell o b g)

def soft (o : Cut) (h : A.Full o.pre) (b : Bool) :=
  frameSum (R.x o b ∘ A.xkey h)

def loud (o : Cut) (h : A.Full o.post) (P : R.Grid) (g : AbsGal F) (b : Bool) :=
  frameSum (R.y o b P ∘ A.ykey h g)

def base : Bool → R.S.Flag := R.soft (front false) A.longest

variable [Session.API]

lemma ends (o b) : FlagEnds (R.reg b).full (R.reg b).neg (R.L o b) (R.J o b) :=
  (R.reg b).ends_pref _

variable [BookAPI]

lemma energy_reg {α : ℕ → Type} [∀ i, Finite (α i)] [∀ i, Nonempty (α i)]
    (r : R.S.Register α) {m : ℝ}
    (h : Tendsto (fun i => (R.S.P i).rate * Real.log (Nat.card (α i))) U.f (𝓝 m)) :
    pairing r.full r.full = m := by
  have h' : Tendsto (fun i => (R.S.P i).rate * (r.e i).full.energy) U.f (𝓝 m) := by
    refine h.congr fun i => ?_
    rw [Exhibit.full, Exhibit.energy_put, ← (Page.one _).point_one, Page.energy_point, Page.dot_one_one]
  simpa only [Register.full, mass, one_mul] using R.S.book_energy h'

lemma energy_full (b) :
    pairing (R.reg b).full (R.reg b).full = (Nat.card A.I : ℝ) + Nat.card A.I := by
  rw [← mul_two]
  exact R.energy_reg _ R.cap_box

lemma energy_L (o b) : pairing (R.L o b) (R.L o b) = Nat.card A.I := by
  suffices pairing (R.L o b) (R.L o b) = R.S.mass * Nat.card A.I by rw [this, mass, one_mul]
  apply Register.energy_pref
  have h := (R.cap o.pre).const_mul (Nat.card A.I : ℝ)
  rw [mul_one] at h
  refine h.congr fun i => ?_
  rw [R.rate, Nat.card_fun, show Nat.card Unit = 1 from Nat.card_unique,
    pow_one, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  ring

lemma energy_J (o b) : pairing (R.J o b) (R.J o b) = Nat.card A.I := by
  have e := (R.ends o b).budget
  rw [energy_full, energy_L] at e
  exact (add_left_cancel e).symm

variable [FrameAPI]

lemma soft_spec (o : Cut) (h : A.Full o.pre) (b) :
    FrameBound (R.soft o h b) (R.reg b).neg (Nat.card A.I) ∧
    FrameSupport (R.x o b ∘ A.xkey h) (R.L o b) := by
  have hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec
      ((R.tile o i).top ∘ R.xvec (A.xkey h j) i a) :=
    fun j => .of_forall fun _ _ => (A.primitive_col ..).map _
  rw [← R.energy_L o b]
  have hL := fun j => R.clean_low (A.xkey h j)
  exact ⟨(R.reg b).x_bound (R.tile o) hL hc (R.x_framed h),
    (R.reg b).x_support (R.tile o) hL hc (R.x_framed h)⟩

lemma loud_spec (o : Cut) (h : A.Full o.post) {P : R.Grid}
    (hP : ∀ j, R.S.Clean (P j)) (g b) :
    FrameBound (R.loud o h P g b) (R.reg b).full (Nat.card A.I) ∧
    FrameSupport (R.y o b P ∘ A.ykey h g) (R.J o b) := by
  have hc : ∀ j, ∀ᶠ i in U.f, ∀ a, PrimitiveVec
      ((R.tile o i).tail ∘ R.yvec (A.ykey h g j) i a) :=
    fun j => .of_forall fun _ _ => (A.primitive_row ..).map _
  rw [← R.energy_J o b]
  have hL := fun j => hP (A.ykey h g j)
  exact ⟨(R.reg b).y_bound (R.tile o) hL hc (R.y_framed h g),
    (R.reg b).y_support (R.tile o) hL hc (R.y_framed h g)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record
