module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Parlor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YearLaw

/-!
# Restricting the crowd
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {W : Palace S} {T : Tower W.B} [T.ProductLaws]
  [LevelPolicy T.K]
variable {a : Watch W T}

variable [HasPicard T.K] [VelocityKit.{0}]

lemma parlor_plain
    (h : (pit W T).Multitalented a.box (gal W T).H) :
    Parlor a (fun v => ∃ d, v = Visitor.plain d) := by
  refine ⟨_,h,?_⟩
  rintro _ ⟨d,rfl⟩
  refine ⟨(a.mic d).r, ⟨?_,?_⟩, a.has d⟩
  · change _ = 1 * d.donor.F * 1⁻¹
    simp
  · intro X x
    rw [show (Visitor.plain d).z = 1 from rfl, T.D.action.act_one]
    rfl

variable {D : Type} (z : D → Visitor W T) (r : ∀ d, (z d).Tape)

lemma tuned_visit (h : (pit W T).Tuned W.gears a.box W.f.tuner) :
    (pit W T).Tuned W.gears (Set.range fun d => (z d).mic (r d)) W.f.tuner where
  sponsor := by
    obtain ⟨serve, cov, ok⟩ := h.sponsor
    refine ⟨serve, ?_, ok⟩
    rintro _ ⟨d,rfl⟩ _
    exact cov (a.mic (z d).d) (a.has _)
  const := by
    obtain ⟨H, hh⟩ := h.const
    refine ⟨H, ?_⟩
    rintro _ ⟨d,rfl⟩
    exact hh (a.mic (z d).d) (a.has _)
  valid := by
    rintro _ ⟨d,rfl⟩
    exact h.valid (a.mic (z d).d) (a.has _)

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
