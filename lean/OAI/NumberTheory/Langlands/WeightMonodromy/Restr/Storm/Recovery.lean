module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Basics

/-!
# Recovering local jets from kites

A convenience statement for the ancestry check. Here both sides are
at the width remaining after ν: the entropy tile natively at that
width and the packet tile after cut ν. When the entropy side comes
equipped with literal tests (`Thick.Layer.Agrees`), one may enter this
comparison starting from its local ramp reading per band.

The function f is only used on a subset: send the entropy-side
solar value of any synchronized pair to its packet-side solar value.
It is well-defined by the Chord property. Plugging in particular
the cues recovers jets by reading with high T. Indeed just one T
makes the error as small as desired.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

variable (C : Chart A) (v : FinPlace P)

def Recovery : Prop :=
  ∀ {ν}, FitsCut D ν →
    let H := rest D ν
    ∀ c, C.Resonates ν v c →
      let B := s.rooms v (s.tile H)
      let F := A.rooms v (C.row ν)
      ∃ f : B → F,
        (∀ g g', Sync c.cert g g' → f (B.prism.send g) = F.prism.send g') ∧
        ∀ x T, Admit r D x → (r.phase v).cost x ≤ H → 0 < T →
          let g := (s.ink.cue H x).scale T
          let g' := (C.cue ν x).scale T
          let reading := B.prism.send g
          Sync c.cert g g' ∧
            ∀ l u, l ≤ u → u - l ≤ T →
              let raw := F.cut l u (shift (f reading) l)
              let dest := A.ar.sp v (C.mark ν x) l u
              raw ≤ dest ∧ rk dest - rk raw ≤ x.mass * ((u-l)^2 / T)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
