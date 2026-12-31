module

public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.Profile.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Splitting a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Jet


variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {l : t.Label G} {s : Sample P G}

variable [Ambient R]

theorem Jet.Setup.slot_splits (h : Setup l s)
    (firm : ∀ f, l.Regular f → Firm l f) (w) :
    Profile.Splits (l.SlotOK w) := by
  intro z U hu a ha
  obtain ⟨q,⟨r,lc⟩,s,b,e⟩ := h.separation.clip h.tape.pos hu ha
  refine ⟨q,s,b,e,?_⟩
  intro x y hx hy hxy
  let z := x ⊔ y ⊓ q
  have hzy : z ≤ y := sup_le hxy inf_le_left
  have reg : l.Regular z := hx.regular.sup h.label h.tape (hy.regular.inf h.label h.tape r)
  refine ⟨firm _ reg, ?_⟩
  · rcases hy.fits with h|⟨B,h⟩
    · exact Or.inl ((Profile.mass_le_mass hzy).trans_lt h)
    · exact Or.inr ⟨B,hzy.trans h⟩


theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.slot_splits [Jet.SetupAPI]
    [T2Space G] [SecondCountableTopology G] {m : PrimeMotion P G}
    (ph : l.Phase m) (w) :
    Profile.Splits (l.SlotOK w) :=
  ph.jetSetup.slot_splits (fun _ => ph.firm) w

end OAI.NumberTheory.Langlands.FundamentalCurve
