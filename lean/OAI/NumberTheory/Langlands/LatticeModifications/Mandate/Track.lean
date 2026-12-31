module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Privilege

/-!
# From an approved crown to the spire path
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {P : Site l y}

/-- A fixed track to all mask summits. -/
structure Track (H : Head P) where
  fan : Fan (P.s.q.oneShape false (H.neutral false))

namespace Track
variable {H : Head P} (T : Track H)

abbrev path : EaglePath P.s :=
  ⟨H.neutral, H.D, T.fan, P.rent⟩

def Good : Prop := T.path.Valid

end Track

namespace Head

variable {H : Head P} {c : Census}

lemma Good.track (h : H.Good c) (p : P.Good) (rat : P.s.Rational) :
    ∃ T : Track H, T.Good :=
  let ⟨f,hf⟩ := EaglePath.exists_path p.sane rat h.fits p.rent_valid
  ⟨⟨f⟩,hf⟩

lemma Good.lit [Bunker.EstateAPI l.ground] (h : H.Good c)
    (p : P.Good) : H.Lit (c.emblem l) := by
  have w := H.k.worthy h.accepted h.fits
  rintro (_|_)
  · exact w.active_plain p.sane.ordinary p.left (p.fits.mono P.left).legal p.stays.x
  · exact w.active_plain p.sane.ordinary p.right (p.fits.mono P.right).legal p.stays.y

end Head

/-- For every allowed province: unary pricing and patch conditions,
simultaneously for both slots. -/
lemma Allows.honest [Bunker.EstateAPI l.ground] (p : P.Good)
    {c : Census} {R : Province l} (g : Allows c P R) :
    R.Honest ∧ R.inside P.s.q ∧
      ∀ d, (c.emblem l).OpenAt (R.legend y (P.s.slot d)) P.t.venue := by
  obtain ⟨H,h,rfl⟩ := g
  have w := (h.lit p false).toSound
  exact ⟨w.honest,w.inside,fun d => w.magic _ _ (h.lit p d).eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
