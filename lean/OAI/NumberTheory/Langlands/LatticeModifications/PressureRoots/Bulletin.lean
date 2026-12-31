module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-!
# Pressure: absolute slope bound and saturation

The part of the pressure results that can be stated before geometry.
Includes the positivity of the RHS and growing widths.
We will *also* require the actual calibrated degree interpretation
of the RHS.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace Word
variable (w : Word l)

def pigment (i : ℕ) :=
  ∑ b ∈ w.a.atSlot i,
    (w.x b).width • S.clock.ink (w.s.side b.col) (w.s.color b.col)

/-- Wage polynomial version of the degree. -/
def volume := w.s.sigma w.a *
  ∏ i ∈ w.a.slots, S.clock.lenRR 0 (S.clock.bleed (w.pigment i))

lemma volume_pos : 0 < w.volume := by
  rw [volume]
  refine mul_pos (w.s.sigma_pos _) (Finset.prod_pos fun i hi => ?_)
  let t (b : w.a.atSlot i) := w.s.color b.1.col
  let x (b : w.a.atSlot i) := (w.x b).width
  have hx : 0 < x := by
    refine lt_of_le_of_ne (fun b => (w.x b).width_pos.le) ?_
    intro e
    obtain ⟨b,hb,hbi⟩ := Finset.mem_image.mp hi
    exact (w.x b).width_pos.ne (congrFun e ⟨b,Badges.mem_atSlot.mpr ⟨hb,hbi⟩⟩)
  rw [show S.clock.bleed (w.pigment i) = S.clock.polar t x by
    rw [S.clock.polar_eq_sum, pigment, ← Finset.sum_attach]
    simp only [Finset.attach_eq_univ, map_sum, map_smul, ClockData.bleed_ink]
    rfl]
  exact S.clock.lenRR_pos _ (S.clock.span_polar_pos (fun b =>
    (w.strict b (Badges.mem_atSlot.mp b.prop).1).1.basic) hx)

end Word

namespace Lab

/-- Legal pressure test in lab Λ: run over any ultrafilter, and
any admissible widths and durations. -/
structure Trial (Λ : Lab S p) (w : Word l) where
  I : Type
  r : Run I w
  U : UFrame I
  valid : r.Valid U.f
  s : Span I
  allowed : Λ.Allowed r.station w.a U.f s
  b : Bank

abbrev Trial.test {Λ : Lab S p} {w : Word l} (a : Trial Λ w) :=
  Λ.assay a.r.station w.a a.b a.s

structure Bulletin (Λ : Lab S p) (w : Word l) : Prop where
  sound (a : Trial Λ w) : a.test.Sound a.U.f
  absolute (a : Trial Λ w) (R) : a.test.Upper a.U.f R w.volume
  saturation (a : Trial Λ w) (R) : w.Unary → a.test.Saturates a.U.f R w.volume
  growing {I : Type} (q : Filter I) [q.NeBot] (r : Run I w) :
    w.Unary → r.Valid q → ∀ b, Λ.Uniform r.station w.a q b w.volume

lemma trial_nonempty (Λ : Lab S p) (w : Word l) : Nonempty (Trial Λ w) := by
  obtain ⟨r,h⟩ := w.running
  let U : UFrame ℕ := ⟨.of atTop⟩
  have v : r.Valid U.f := h.mono (Ultrafilter.of_le _)
  obtain ⟨b,hb⟩ := w.nonempty
  obtain ⟨T,t⟩ := (Λ.allowed r.station w.a (by intro; positivity) (v.large hb)).exists
  exact ⟨⟨ℕ,r,U,v,_,t,.joint⟩⟩

end Lab
end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
