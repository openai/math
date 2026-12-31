module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Payment width coefficient capsule

Short coefficients for width. We make explicit at a Paid deposit
the formula for its reader heart, and why its year factors are
just the subquotients of windowed wires.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT.Lamp

open scoped Ac

variable {B : Bench}

/-- The short factor `p.Short` is literally built by
membership `p.film.Clear`. Check this is precisely quotients of
wires skimmed to width, and closed under subquotients. Arrows
full by construction (`Film.clear` FullSub). -/
structure WellMeasured (p : Lamp B) : Prop where
  width (X) : p.film.Clear X ↔
    ∃ (Y : B.N) (f : Mor (p.film.incl (p.film.skim (p.eval Y))) X), f.Epic
  sub {X Y} (f : Mor X Y) : f.Monic → p.film.Clear Y → p.film.Clear X
  quot {X Y} (f : Mor X Y) : f.Epic → p.film.Clear X → p.film.Clear Y
  length (X : p.Short.C) :
    len p.Short.C X = p.factor * len p.C (p.film.incl X)

lemma Full.wellMeasured {p : Lamp B} (hp : p.Full) : p.WellMeasured where
  width X := by
    constructor
    · intro h
      obtain ⟨Y,f,hf⟩ := hp.roof X
      have k : (p.film.depth (p.eval Y)).range ≤ f.ker := by
        rw [Mor.range_le_ker_iff, ← p.film.natural, (show p.film.depth X = 0 from h), Mor.seq_zero]
      refine ⟨Y, Sb.desc _ f k, ?_⟩
      rw [← Sb.proj_desc _ f k] at hf
      exact hf.of_seq
    · rintro ⟨Y,f,hf⟩
      exact Film.Clear.quot (p.film.skim (p.eval Y)).2 hf
  sub _ i h := h.sub i
  quot _ i h := h.quot i
  length := p.film.length

end PIT.Lamp

namespace Teller.Deposit

open Supply Emission Wall

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
    {Q : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) Q}
    {b : x.Buttons} {j : ℕ → ℕ}

/-- Applicability for genuine width coefficients via genuine mints on steps.
`reader` is the heart for minting on the paid display. -/
theorem Fits.measure (h : D.Fits b j) :
    U.CI ∧ D.berth.B.reader.heart = Heart.step U (fun i => (p i).Short) ∧
      (∀ i, (p i).WellMeasured) :=
  ⟨h.ci, rfl, fun i => (h.aboard.full i).wellMeasured⟩

end Teller.Deposit
end OAI.NumberTheory.Langlands.LatticeModifications
