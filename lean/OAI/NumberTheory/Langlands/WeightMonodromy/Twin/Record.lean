module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Rate
public import OAI.NumberTheory.Langlands.Register
public import OAI.ArithmeticGeometry.Langlands.WordFrame
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.ScoreComplete

/-! Twin sessions. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands
open _root_.NumberField _root_.Filter Vertical Panel
open scoped Topology

/-- Two row systems placed in `I` slots. -/
structure ArrayPair (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] where
  s : Bool → Side F E
  I : Type
  [fin : Fintype I]
  seat : ∀ q, (s q).ι ↪ I
  longest : Function.Surjective (seat false)

attribute [instance] ArrayPair.fin

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable (A : ArrayPair F E)

namespace ArrayPair

abbrev Γ (n : ℕ) := ∀ q, (A.s q).Tape n
abbrev Box (n : ℕ) := Unit → A.I → A.Γ n
abbrev Ω (n : ℕ) := A.Box n × A.Box n

abbrev Full (q : Bool) : Prop := Function.Surjective (A.seat q)

def order {q} (h : A.Full q) : (A.s q).ι ≃ A.I :=
  Equiv.ofBijective (A.seat q) ⟨(A.seat q).injective, h⟩

def Congr (n : ℕ) (g h : AbsGal F) : Prop :=
  (A.s false).R.Congr n g h ∧ (A.s true).R.Congr n g h

def board (T : Set (FinPlace F)) := galBoard A.Congr T

end ArrayPair

def U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
lemma U_top : U.f ≤ atTop := Ultrafilter.of_le _

def ArrayPair.Prepared (k : ℕ) : Prop :=
  ∀ q, ApproxBasis (fun j => (A.s q).R.col ((A.s q).R.frame j)⁻¹) k

/-- A Twin recording session. -/
structure Record where
  T : Set (FinPlace F)
  k : ℕ
  c : ℝ
  c_pos : 0 < c
  n : ℕ → ℕ
  large : Tendsto n U.f atTop
  C : ℝ
  β : ℝ
  C_pos : 0 < C
  β_nonneg : 0 ≤ β
  prep : A.Prepared k
  S : Session U (fun i => A.Ω (n i))
  rate (i) : (S.P i).rate = speed (n i)
  sparse (i) : (S.P i).Sparse
  scene (i) : Scene (A.board T) (k + 1) c (n i) (len _) (S.X i)
  single (i) : (scene i).Single
  multi (i) : (scene i).Multi

namespace Record
variable {A} (R : Record A)

def sample : Set (FinPlace F) := {x | Hit (A.s false) (A.s true) R.C R.β x}

structure Height (y : ℕ → ℝ) : Prop where
  window : ∀ᶠ i in U.f, y i ∈ Vertical.window (R.n i)
  missing : Tendsto (fun i => missingMass R.sample (y i) R.c) U.f (𝓝 0)
  small : Tendsto (fun i => speed (R.n i) * y i) U.f (𝓝 0)

theorem mass : R.S.mass = 1 := by
  apply R.S.mass_eq
  exact tendsto_const_nhds.congr (fun i => (R.scene i).length.symm)

lemma slow : Tendsto (fun i => speed (R.n i)) U.f (𝓝 0) := speed_zero.comp R.large

lemma cap (q : Bool) :
    Tendsto (fun i => speed (R.n i) * Real.log (Nat.card ((A.s q).Tape (R.n i)))) U.f (𝓝 1) :=
  (A.s q).capacity.comp R.large

lemma cap_Γ :
    Tendsto (fun i => speed (R.n i) * Real.log (Nat.card (A.Γ (R.n i)))) U.f (𝓝 2) := by
  convert (R.cap true).add (R.cap false) using 2
  · simp only [ArrayPair.Γ, Nat.card_pi, Nat.cast_prod]
    rw [Real.log_prod (by intros; exact_mod_cast Nat.card_pos.ne')]
    simp [mul_add]
  · norm_num

lemma cap_box :
    Tendsto (fun i => (R.S.P i).rate * Real.log (Nat.card (A.Box (R.n i)))) U.f
      (𝓝 (Nat.card A.I * 2)) := by
  refine (R.cap_Γ.const_mul _).congr fun i => ?_
  rw [Nat.card_fun, Nat.card_fun, show Nat.card Unit = 1 from Nat.card_unique,
    pow_one, Nat.cast_pow, Real.log_pow, R.rate]
  ring

lemma cap_Ω :
    Tendsto (fun i => (R.S.P i).rate * Real.log (Nat.card (A.Ω (R.n i)))) U.f
      (𝓝 (Nat.card A.I * 2 + Nat.card A.I * 2)) := by
  refine (R.cap_box.add R.cap_box).congr fun i => ?_
  rw [Nat.card_prod, Nat.cast_mul, Real.log_mul, mul_add] <;> exact_mod_cast Nat.card_pos.ne'

def all : R.S.Register (fun i => A.Ω (R.n i)) where
  e _ := Exhibit.plain _
  bounded := R.cap_Ω.isBoundedUnder_le

def reg : Bool → R.S.Register (fun i => A.Box (R.n i))
  | false => R.all.left
  | true => R.all.right

lemma mild {x : ∀ i, Reading (A.Ω (R.n i))} : R.S.Mild (fun i => (x i).point) := by
  simpa [all] using R.all.mild_point (x := x)

lemma calm {δ : ℕ → Type} {x : ∀ i, δ i → Reading (A.Ω (R.n i))} :
    R.S.Calm (fun i a => (x i a).point) := by
  simpa [all] using R.all.calm_point (x := x)

end Record
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
