module

public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
import OAI.NumberTheory.Transcendence.Geo.Along.RBC

/-! # Finiteness and base change on cells -/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.LogFam

open DiffSpace

attribute [local irreducible] derived space Map.space spaceScalar Cell.coh Cell.cohNat

public theorem CohFacts.assemblyStep [EvalFacts] : CohFacts where
  vertex_finite s _ A proj adm :=
    letI := A.evalAction derived s.spSections
    let h := EvalFacts.vertex_finite .all s proj adm
    ⟨h.below, h.above, h.finite⟩
  finite {_} _ _ {_} s _ {_} _ {X} c proj adm :=
    letI := evalScalar derived X s.spSections
    let h := Cell.isHFinite_coh (eval derived X) c
      (fun _ => EvalFacts.eval_finite .all s proj adm _)
    ⟨h.below, h.above, h.finite⟩
  vertex_hbc {_ _} _ _ σ {_ _} t _ s _ {_ A B _} adm ft bc square flat := by
    let := B.evalAction derived t.spSections
    let := A.evalAction derived s.spSections
    exact Cx.Hom.RBC.hbc (EvalFacts.vertex_rbc .all σ t s adm ft bc square
      (flat.imp_right And.left)) (flat.imp_right And.right)
  hbc {_ _} _ _ σ {_ _} t _ s _ {_} _ {X Y _ f} c adm ft bc square flat := by
    let := evalScalar derived X t.spSections
    let := evalScalar derived Y s.spSections
    have r : (f.eval derived).RBC σ :=
      EvalFacts.eval_rbc .all σ t s adm ft bc square (flat.imp_right And.left)
    exact (r.cohNat c).hbc (flat.imp_right And.right)

end OAI.NumberTheory.Transcendence.LogFam
