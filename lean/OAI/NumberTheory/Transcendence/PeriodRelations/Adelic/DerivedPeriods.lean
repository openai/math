module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Basic

/-!
# Derived periods via jumps

For stability under arbitrary Hodge-defined unique image constructions,
it is particularly convenient to formulate the condition on a period as
a universal covariance. Under an automorphism σ of ℂ over ℚ and two
points of the field of period values it transforms as expected in Betti
coordinates. One only asks this when finitely many generators transform as
expected. We encode the finite condition by a filter.

Under the locus theorem this is equivalent to singleton determination by
a Hodge-defined constructible relation (even by a closed one).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Matrix Filter Groups

variable {p : ℕ} [Fact p.Prime]

structure Jump (i : qbar →+* PadicAlgCl p) where
  σ : ℂ ≃+* ℂ
  src : PadicAlgCl p ≃+* ℂ
  dst : PadicAlgCl p ≃+* ℂ
  src_i (a : qbar) : src (i a) = a.val
  dst_i (a : qbar) : dst (i a) = a.val

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Jump

variable {i : qbar →+* PadicAlgCl p}

/-- A period vector covaries across a jump. -/
def Moves (j : Jump i) (P : GL n ℂ) (x : n → PadicAlgCl p) : Prop :=
  j.σ ∘ (P⁻¹.val *ᵥ (j.src ∘ x)) = P⁻¹.val *ᵥ (j.dst ∘ x)

/-- A map-valued period covaries across a jump. -/
def MovesMap (j : Jump i) (P : GL n ℂ) (Q : GL m ℂ) (x : Matrix m n (PadicAlgCl p)) : Prop :=
  (Q⁻¹.val * x.map j.src * P.val).map j.σ =
    Q⁻¹.val * x.map j.dst * P.val

/-- The transport matrix accompanying the field automorphism in de Rham coordinates. -/
def mat (j : Jump i) (P : GL n ℂ) : GL n ℂ :=
  P * GeneralLinearGroup.map j.σ.toRingHom P⁻¹

end Jump

def moves (V : PackPred) (i : qbar →+* PadicAlgCl p) : Filter (Jump i) :=
  Filter.generate {S | ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n)
    (P : Pack n) (x : n → PadicAlgCl p), V P ∧ IsGen i P x ∧
    S = {j | j.Moves (P (algebraMap qbar ℂ) 1) x}}

/-- Derived vector. -/
def Derived (V : PackPred) (i : qbar →+* PadicAlgCl p)
    (P : GL n ℂ) (x : n → PadicAlgCl p) : Prop :=
  ∀ᶠ j in moves V i, j.Moves P x

/-- Map form. -/
def DerivedMap (V : PackPred) (i : qbar →+* PadicAlgCl p)
    (P : GL n ℂ) (Q : GL m ℂ) (x : Matrix m n (PadicAlgCl p)) : Prop :=
  ∀ᶠ j in moves V i, j.MovesMap P Q x

lemma IsGen.derived {V : PackPred} {i : qbar →+* PadicAlgCl p}
    {P : Pack n} {x : n → PadicAlgCl p} (h : IsGen i P x) (hP : V P) :
    Derived V i (P (algebraMap qbar ℂ) 1) x :=
  Filter.GenerateSets.basic ⟨n, inferInstance, inferInstance, P, x, hP, h, rfl⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
