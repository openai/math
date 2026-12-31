module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw

/-!
# Certificate for a measurement bound

Cf. P4 `chern:collapse` and `collapse:bound`. A target additive measurement Q
on support. Its boundedness can often be proved from finite symbolic data
accompanying its construction. Along each path in this certificate we can
"pay" directions d out of the polarization, using a monotonicity threshold
argument. This lets us assume d free later, provided we can also bound on
the intersection with d. A cover of supports reduces to its pieces, and on
the leaves we require Q to be given by symbols applied to χ.

Only payments consume depth; support covers have no cost in the estimate. All
dependences of the resulting bound are recorded: depth, degree j and size
of symbol expressions, degree of χ, aperture and evaluation bounds for
free directions and directions ever paid. In particular, **no dependence**
on further refinement data. `Q` and `χ` are both the full polynomials,
before evaluation.

This file defines the certificate; theorem separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open Lab MvPolynomial


variable {ι : Type} [Finite ι] {E X : Type} [AddCommMonoid E]

/-- A degree-`j` symbol has cost ≤ `c` if it's a sum of products of `j`
free directions, with coefficients of total norm at most `c`. Presented
inductively. -/
inductive Cost (free : Set (ι → ℝ)) : ℕ → MvPolynomial ι ℂ → ℝ → Prop
  | zero {j} : Cost free j 0 0
  | one : Cost free 0 1 1
  | step {j A c} : Cost free j A c → ∀ {u}, u ∈ free →
      Cost free (j + 1) (Euler.dir (rc u) * A) c
  | add {j A B c d} : Cost free j A c → Cost free j B d → Cost free j (A + B) (c + d)
  | smul {j A c} : Cost free j A c → ∀ z : ℂ, Cost free j (z • A) (‖z‖ * c)
  | mono {j A c d} : Cost free j A c → c ≤ d → Cost free j A d

/-- Cost certificate `CanBound S v χ Q j c pay r free dep` on joint support
`r`, with `pay` the payable directions, `free` the already-paid and other
controlled directions, and `dep` the budget of further payments along any
one path in the certificate. -/
inductive CanBound (S : E → X → Prop) (v : E → ι → ℝ)
    (χ Q : X → MvPolynomial ι ℂ) (j : ℕ) (c : ℝ) (pay : Set E) :
    List E → Set (ι → ℝ) → ℕ → Prop
  | leaf {r free dep A} (cost : Cost free j A c)
      (eq : ∀ x, Joint S r x → Q x = Euler.diff A (χ x)) :
      CanBound S v χ Q j c pay r free dep
  | cover {r free dep d e} (dom : ∃ g ∈ r, Dom g (d + e))
      (left : CanBound S v χ Q j c pay (d :: r) free dep)
      (right : CanBound S v χ Q j c pay (e :: r) free dep) :
      CanBound S v χ Q j c pay r free dep
  | spend {r free dep d} (h : d ∈ pay)
      (overlap : CanBound S v χ Q j c pay (d :: r) free dep)
      (paid : CanBound S v χ Q j c pay r (insert (v d) free) dep) :
      CanBound S v χ Q j c pay r free (dep + 1)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
