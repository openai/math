module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EtReady
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Matrix
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed

/-!
# Simultaneous measurement with absolute spot checks

This interface strengthens basic measurement by remembering:
* a full setup with an archimedean completion;
* path and level data;
* compatibility of the absolute p-adic comparison with the flag,
  on fibers over algebraic numbers viewed in the algebraic p-adic field.
  We require it for any embedding of the algebraic numbers; the
  embedding also specifies the restriction to constants of the
  testing path which fixes the coordinates on étale cohomology.

The vertical and crystalline stations can then combine their respective
comparison assertions for families with the spot checks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Groups MeasureET Deep Arith.Local Betti Polynomial

abbrev Stage.tracePt (S : Stage)
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (x : K) (hx : S.On x) :
    TracePt S.base.line where
  Ω := K
  x := x
  ok := hx.ne_zero

section

variable [StiffGeometry]

namespace Setup.RoutePack

variable {S : Setup} {p : Nat.Primes} {τ : ℂ} {r : S.Capsule τ}
    (g : RoutePack r p)

/-- The absolute comparison from de Rham coordinates to ET path coordinates. -/
abbrev pathMatrix (pp : PP) (q : ℕ) [Fact q.Prime] (x : Qpbar q)
    (hx : S.On x) (a : g.K.Arrow (S.tracePt x hx)) :=
  pp.matrix (p := q) (X := S.atPt x) (i := S.r) (fun i => S.specialize x hx (r.e i))
    (g.T.basis (y := S.tracePt x hx) q a)

/-- Spot checks. The path is existential: its action on constants has to
be the given embedding, but its geometric winding doesn't matter. -/
def Spots (pp : PP) (t : Sys ⊥ Unit) (X : Sys ⊥ S.T) : Prop :=
  ∀ (q : Nat.Primes) (ι : qbar →+* Qpbar q) (x : Qpbar q) (_ : IsAlgebraic ℚ x)
    (hx : S.On x),
    ∃ a : g.K.Arrow (S.tracePt x hx),
      g.K.inc a = ι ∧
      let P := (g.pathMatrix pp q x hx a).map ((pEmbed q ι).comp (BD.inc q).toRingHom)
      IsUnit P ∧
        IsGood P (r.H.pairPoly.map (eval₂RingHom (algebraMap ℚ ℂ) (pEmbedAlg q ι x)))
          S.P.bC.val ((gl1 (t.pp q ι)).val ^ S.r) (X.pp q ι).valᵀ

end Setup.RoutePack

open Filter

def Skeleton (pp : PP) (geo : GeoPred) (t : Sys ⊥ Unit) : Prop :=
  ∀ (p : Nat.Primes) {n : Type} [DecidableEq n] [Fintype n] (Y : Sys ⊥ n), geo ⊥ Y →
    ∀ᶠ d : ℕ in atTop,
      ∃ (S : Setup) (r : S.Capsule (gl1 t.P).val) (g : Setup.RoutePack r p) (X : Sys ⊥ S.T),
        S.Full p ∧ geo ⊥ X ∧ Realizes X r.H.core g.D.rho ∧
        g.Spots pp t X ∧ (Y.tateTwist t d).Subquotient X

theorem Skeleton.measures {pp : PP} {geo : GeoPred} {t : Sys ⊥ Unit} {a : Append}
    (h : Skeleton pp geo t)
    (k : ∀ (p : Nat.Primes) (S : Setup) (r : S.Capsule (gl1 t.P).val) (g : Setup.RoutePack r p)
        (X : Sys ⊥ S.T), S.Full p → g.Spots pp t X →
        a p X r.H.core g.D.rho) :
    Measures geo t a := by
  intro p n _ _ Y hY
  apply (h p Y hY).mono
  rintro d ⟨S,r,g,X,f,geo,real,sp,sq⟩
  exact ⟨_,_,_,_,_,_,X,_,_,geo,real,k p S r g X f sp,sq⟩

end

end OAI.NumberTheory.Transcendence.MumfordTate.M
