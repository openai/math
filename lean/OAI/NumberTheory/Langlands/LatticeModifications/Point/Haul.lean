module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-! Harvest paycheck. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

structure Buffet.Sizes (b : Buffet) (D : Dress) : Prop where
  width : D.W = b.W
  count : (D.n:ℝ) + 1 = b.N

namespace Study

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {I : Type} (s : Study l I)

def haul (a : ℝ) :=
  S.clock.nominal (s.t.sched.reference s.j)
    (fun c : s.f => s.t.sched.color c.val) (fun _ => a)

variable {s} {b : Buffet} {D : Dress}

lemma Wears.haul (w : s.Wears D) (h : b.Sizes D) :
    s.t.sched.harvest D.hull = s.haul (b.N * b.W) := by
  rw [Schedule.harvest_eq w.hull,Schedule.yield_eq _ _
    (D.hull_face.trans w.face).le]
  unfold Study.haul
  congr 1
  funext c
  simp [D.hull_width ((show s.f ⊆ D.f from w.face.ge) c.property), h.count,h.width]

lemma Wears.mass (w : s.Wears D) (h : b.Sizes D)
    (n : b.n = S.clock.totalDim) :
    s.t.sched.harvest D.hull ∈ Set.Icc 0 (b.B ^ b.n * s.haul (b.N * b.q)) := by
  refine ⟨w.valid.strict.harvest_pos.le, ?_⟩
  rw [w.haul h, n, Study.haul, Study.haul,← S.clock.nominal_smul,
    Buffet.W, ← mul_assoc,mul_comm _ b.B]
  exact le_refl _

end Study
end OAI.NumberTheory.Langlands.LatticeModifications.Point
