module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts

/-! Measuring line through prescribed ordinary locus. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.LineGeometry

open AlgebraicGeometry CategoryTheory Polynomial

variable {k : Type} [Field k]

def ordAff (L : LineGeometry k) : Sp L.line.R ⟶ Sp k[X] :=
  Sp.map (algebraMap k[X] _)

lemma ordAff_def (L : LineGeometry k) :
    L.ordAff = Sp.map (algebraMap k[X] _) := rfl

@[reassoc (attr := simp)] lemma ordAff_inc (L : LineGeometry k) :
    L.ordAff ≫ L.aff.inc = L.ord := rfl

instance (L : LineGeometry k) : IsOpenImmersion L.ordAff :=
  IsOpenImmersion.of_isLocalization L.line.d

class Existence : Prop where
  exists_for {k : Type} [Field k] [CharZero k]
    (U : (Sp k[X]).Opens) (hne : U ≠ ⊥)
    (hz : ∀ x : Sp k, Sp.map (evalRingHom 0) x ∉ U) :
    ∃ L : LineGeometry k,
      L.D.support.compl = L.ord.opensRange ∧ U = L.ordAff.opensRange

end OAI.NumberTheory.Transcendence.MumfordTate.M.LineGeometry
