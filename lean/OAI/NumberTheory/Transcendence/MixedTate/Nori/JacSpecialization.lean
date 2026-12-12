module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Based
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-! # Specializing maps to algebraic groups -/

public section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

/-- A complex based map of pairs, source defined over qbar, target an algebraic group,
can be specialized preserving its kernel on homology. -/
class JacSpecialization : Prop where
  specialize {D X : SchFT qbar} [IsReduced (D.baseChange cq).X]
      {d : D ⟶ X} {G : AGp (Sp ℂ)}
      [Smooth G.alg.π] [IsQuasiProjective G.alg.π] {p : SFT.base _ ⟶ G.alg}
      {f : Based d p cfiber} (hf : f.IsAlg) :
      ∃ (H : AGp (Sp qbar)) (q : SFT.base _ ⟶ H.alg) (n : X ⟶ H.alg)
        (e : d ≫ n = D.toBase ≫ q),
        (Based.ofMor d q n e).push.ker = f.push.ker ∧
        (Function.Surjective f.push → Function.Surjective (Based.ofMor d q n e).push) ∧
        Smooth H.alg.π ∧
        (PathConnectedSpace (G.alg.pt cfiber) → PathConnectedSpace (H.alg.pt qfiber)) ∧
        (IsProjective G.alg.π → IsProjective H.alg.π)

end OAI.NumberTheory.Transcendence.MixedTate
