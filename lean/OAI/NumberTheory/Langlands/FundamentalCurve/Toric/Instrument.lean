module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor

/-!
# Separation interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R] {s : Spin}

/-- A chime with attachments to observe torsion shifts. -/
structure Instrument (R : Arith) [Coherent R] [NeutralTensor R] (s : Spin) where
  n : ℕ
  chime : Chime R (sameRow (d := s.d) (k := s.k)) n
  watch : Reg R
  shift : Shift s.posn chime.a watch
  reading : Grid s → (chime.z ⊗ᵣ watch).Cut
  amp : ℝ
  p : ℕ
  rep : s.posn → Fin n → Fin n

namespace Instrument
variable (j : Instrument R s)

@[implicit_reducible] def sensor : Sensor R s :=
  ⟨_, j.reading⟩

@[implicit_reducible] def drum : Drum R s where
  watch := j.watch.b
  word := j.chime.a.b
  x := j.shift.x
  act i := (j.shift.sh i).iso.hom
  f := (j.chime.cell.x.scale j.amp).raw

structure Plays (H : Axes R) (l : Lens) (ε : ℝ) : Prop where
  size : Chime.Size j.p j.rep
  good : j.chime.Good j.p j.rep
  time : j.chime.time = 1
  drum : j.drum.Good (H s.A)
  sensor : j.sensor.Good H l
  pos : 0 < j.amp
  lo : j.chime.cell.lo = j.amp⁻¹
  fixes i a :
    (j.chime.cell.x a ⊗ₛ 0).mv (j.shift.sh i) =
      j.chime.cell.x a ⊗ₛ 0
  targets i k : i ≠ k → ∃ e, Signed (s := s) e ∧
    ∀ n ≤ l.n, ∃ δ, (1 / s.u + (n * (s.massInv*j.amp / (j.p:ℝ)^4) + δ) ≤ ε) ∧
      j.shift.Witness ((j.chime.delta i k).reps n)
        (fun a => j.reading (key e a ^ n)) δ

end Instrument

/-- Chimes/drums uniformly at any accuracy. -/
def Separation (H : Axes R) :=
  ∃ l : Lens, ∀ ε > (0:ℝ), ∀ U : ℝ,
    ∃ (s : Spin) (_ : s.Era ε) (_ : U ≤ s.u) (j : Instrument R s),
      j.Plays H l ε
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
