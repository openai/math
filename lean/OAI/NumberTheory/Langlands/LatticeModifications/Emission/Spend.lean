module

public import OAI.NumberTheory.Langlands.LatticeModifications.ResizeBudget
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Painting.Brush
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Shunt
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Compass
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Literal
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh

/-!
# Wage handshake across layouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT _root_.Filter _root_.CategoryTheory Wall Lab Teller
open scoped Ac

section

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {T : Theme I} {x : Years K T}
  {R : Wall.Roster} {S : Wall.Shape R} {U : UFrame I} {a b : x.Layouts}
  {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : T.Records}
  {w : x.Wide} {P : Counter S F}
  {D : Deposit (m.station U F) (x.wide w m) P}

namespace Years

variable [BerthLaw] [DepositLaw] [Forge.DialLaw]

theorem Enlarges.voyage (h : x.Enlarges U a b p s F m)
    (D : Deposit (m.station U F) (x.wide w m) P)
    (i : (D.redress a).Fits p s) :
    (D.redress a).berth.Voyage (D.redress b).berth
      (A := (x.resize a).scene U F m) (B := (x.resize b).scene U F m)
      (D.redress a).door (D.redress b).door
      ((h.toGrowth.includes F m).seeds F.plainHead.eff) (.id _) := by
  refine ⟨((h.toGrowth.includes F m).seeds P.ledger.heading.eff),?_,?_,?_⟩
  · exact ⟨(h.toGrowth.includes F m).graph,.id _,rfl,fun _ _ => rfl⟩
  · have f := i.served
    have g := (moveFits i h.tgt).served
    refine Berth.Reaches.of_link f.on_ g.on_ (Direction.Pass.refl _).finance (r := 1) ?_
    have credit := i.toPosted.credit (w := (x.resize a).wharf m U F) i.ci rfl
    choose q e using fun v : P.footing.Ray =>
      credit _ _ (i.healthy.open_footing _ v.property)
    have span := spans_spokes (I := I) P i.healthy
    exact (D.paint.sharedLink h (q := q) (θ := spokes I P)
      ⟨fun v => (e v).stocks, fun v =>
        Funds.backs (w := (x.resize a).wharf m U F) P D.office (e v)⟩
      f.polished.toStocked g.polished.toStocked span.covers span.enters).some
  · exact D.paint.redressDoor _ h.toGrowth

end Years
end

theorem spend [EnlargeLaw] [AngleLaw] [BerthLaw] [DepositLaw] [Forge.DialLaw]
    [DayLaw] [Price.InitialAPI] [Lab.BookLaw] [SealLaw] :
    ResizeWageLaw where
  carry := by
    intro _ K _ I T x R S U a b p s F m w P h D i c k g
    have j := moveFits i h.tgt
    have A := h.src.choose_spec.lights c
    have B := h.tgt.choose_spec.lights c
    have t : x.Enlarges U a a p s F m :=
      ⟨⟨.of_forall fun _ => Set.Subset.rfl,.of_forall fun _ => le_rfl,
        h.common.enlarge (.of_forall fun _ _ v => ⟨v.1,v.1⟩)⟩,h.src,h.src⟩
    have u := t.voyage D i
    rw [Hedge.Includes.literallyRefl] at u
    exact Berth.shunt A.ready A.staffed B.staffed (h.points c)
      i.served.on_ j.served.on_ u (h.voyage D i) (i.sends.valid c) (j.sends.valid c) g

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
