module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightHeightSlot
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightFacts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform

/-!
# Slot transform conclusion

Main result `fc:ht:slot` for phase systems: functor and height formula.
See Transform.Facts (construction, translation, preserving uncompleted
category, rank and degree); SlotTransform (on families at the same stage;
`hvec` is the formula on heights — both sides within the same Hilbert
space and `.val` simply means inclusion into the ambient space).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED TimeGroup _root_.MeasureTheory Transform

def SlotConclusion [Division] : Prop :=
  ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {m : PrimeMotion P G}
    (_ : t.Full) (_ : l.Phase m)
    {s : Scalar R} (_ : s.Valid)
    (c : Bool) (_ : c = true → R.FormComplete),
    let D := m.sample.D
    HeightFacts.Holds D s c ∧
    Facts l m.sample c ∧
    ∀ f : Profile G, l.Regular f →
      (∃ B : Box L, f ≤ B.profile) →
      ∀ w : ℝ,
        l.SlotOK w f ∧
        SlotTransform D D.sub c c s (phi l m.sample c w f)
          t.mult (l.slots.slot w f).deg f ∧
        let V := D.heightRep s c
        ∀ x : V, Integrable (fun z => f.signal z • V.ρ z⁻¹ x) (kappa G) ∧
          f.mean V x = ∫ z, f.signal z • V.ρ z⁻¹ x ∂kappa G

end OAI.NumberTheory.Langlands.FundamentalCurve
