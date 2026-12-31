module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License

/-! # Licensing the ordinary sampler -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

/-- Availability of friends for a crest in the ordinary world.
In particular, no degree terminology needed to state this. -/
def Total {Y : Deck O Empty} {ct : Y.Activation r C} (crest : Y.Crest ct) : Prop :=
  ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
    (j : Y.Chart b), j.OnShort ct fun a => ∀ {d}, d ∈ b.event r → ∀ z,
      ∃ f : C.Framed, crest.friend a z d f 0 ∧ f.strings = a.path.strings z

def License.skill (law : License R) : Skill R where
  Empowers {_ _ _ _ _ _ C} ct vertical :=
    ∃ crest P, law.Certifies crest P vertical ∧ Total (ct := ct) crest ∧
      (World.plain C).Compatible ct P

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
