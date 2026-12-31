module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glossary
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.JSum

/-! # Period as evaluated by creation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Moray Wall AG AG.Space Rialto
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {Q : (g.shape g.base).Center}
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkProper (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [JetOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [MarkerOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]

lemma agrees (gl : Q.Glossary)
    (t : Locker.Request Q) (v : t.Valid) (b : t.Package)
    {a : ℕ} {x : (g.shape g.base).Scroll () a} {n : ℤ} (hx : x.HasDegree n)
    {e} (he : e ≤ (plan g).dim)
    {r} (h : Pegged
      (fun ζ : Peg l a => ζ.weight (bounded.act
        (Corr.transpose (created t ((plan g).dim - e))) x))
      r) :
    Stamp (subject t) x e r := by
  refine ⟨h.off, ?_⟩
  intro j ζ tie _ _ _ shoot w
  rw [h.onPeg j ζ tie]
  apply congrArg (fun q : ℚ => (q : ℂ))
  cases t with
  | bare a =>
    let := a
    exact gl.bare_period b _ hx w
  | marker z s q =>
    exact gl.marker_period b v.2.2 he hx w

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

