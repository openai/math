module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaComparator
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Identification

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate


open Kuga MixedTate.Elliptic

structure Full (geo : GeoPred) (R : FrameRule ⊥ (RI ⊥)) : Prop extends Claims geo where
  newform_definition : Identification
  newform_theory : Theory
  twistBy_unique (f : Form) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (g g' : Form) : TwistBy f g χ → TwistBy f g' χ → g = g'
  kuga : KS geo R
  /-- There is no ambiguity up to algebraic changes of bases (even along twists). -/
  unique (f g : Form) (P Q : GL (Fin 2) ℂ) :
    Twist f g → HasPeriod geo f P → HasPeriod geo g Q →
      ∃ B D : GL (Fin 2) ℂ, IsRationalPoint qbar B ∧ IsRationalPoint qbar D ∧
        P * B = D * Q
  /-- These are precisely the period matrices from KS, in **any**
  of the models, levels and frames. -/
  exact_ks {M n : ℕ} {T : KSModel M} (S : Space T n)
    (f : Newform n) (h : f.level ∣ M)
    {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι) (p) :
    HasPeriod geo ⟨n, f⟩ p ↔ S.IsPeriod r f p

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
