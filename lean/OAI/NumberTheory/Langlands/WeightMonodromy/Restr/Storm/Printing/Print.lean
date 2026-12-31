module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Basics

/-!
# Generic recovery at root

Given just a family of local solar readings at one tile width and one
place, recover the *generic* mark and packet pad. Use with the
`ancestral` construction (`Layer.Agrees`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  (A : Source s Ω D) (v : FinPlace P)

def Printing : Prop :=
  ∀ x, Admit r D x → (r.phase v).cost x ≤ D →
    let U := s.ink.mark D x
    let Q := s.rooms v (s.tile D)
    let cue := s.ink.cue D x
    let y := fun T => Q.prism.send (cue.scale T)
    (∀ u, u = U ↔
      s.R.Approximable u ∧
      ∀ t : ℝ, 0 < t → s.R.sp v u 0 t = ⨆ T, ⨆ (_ : t ≤ T), Q.cut 0 t (y T)) ∧
    A.comp.Rec cue ∧ cue.gt 0 = U ∧
    ∀ g, A.comp.Rec g → g.gt 0 = U → (A.comp.S g).gt 0 = A.pad x

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
