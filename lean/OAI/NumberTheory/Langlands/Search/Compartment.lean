module

public import OAI.NumberTheory.Langlands.Search.Lift
public import OAI.NumberTheory.Langlands.Prism.Adjusts
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs

/-!
# Paid Gaussian lift (generic data and local comparisons)

Units as in `IsGLift`. In particular, both distances and degree of the
destination are in actual search units. In the application they are already
rescaled by s = 1/(√(den L) Λ) compared with the unscaled lift. Thus Lovász
flag degrees scale by s² on transported bounded flags.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]

structure BasicCompartment (Λ : ℝ) (D : Degree L) (E : Degree S) (H : Score L → Score S)
    : Prop extends IsGLift Λ H where
  source : D.Neutral
  target : E.Neutral
  tuple (k : ℕ) : ExtendsLift Λ H (2^k)
  lovasz {f} : Score.Bounded f →
    ↑(den L * Λ^2) * E.lovasz (H f) = D.lovasz f
  hn {f} : Score.Bounded f →
    H (D + f.degree).hn = (E + (H f).degree).hn

variable {X Y : Type} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  {o : X} {p : Y}

/-- Local intertwining, in search units. The target local space is intended to be
metrically complete (image points needn't be in a finite frame). -/
structure LocalCompartment (Λ : ℝ) (D : Degree L) (E : Degree S) (H : Score L → Score S)
    (n : ℝ) (P : Prism L o) (Q : Prism S p) (T : X → Y)
    : Prop extends BasicCompartment Λ D E H where
  dist {x y} : IsScalarBound o x → IsScalarBound o y →
    d₂ (T x) (T y) = d₂ x y / (Real.sqrt (den L) * Λ)
  send {f} : Score.Bounded f → T (P.send f) = Q.send (H f)
  local_hn {x} : IsScalarBound o x →
    ∃ D' E', P.Adjusts D n x D' ∧ Q.Adjusts E n (T x) E' ∧ H D'.hn = E'.hn

end OAI.NumberTheory.Langlands.Search
