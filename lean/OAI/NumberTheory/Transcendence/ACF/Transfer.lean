module

public import OAI.NumberTheory.Transcendence.ACF.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local

/-!
# ACF transfer interface

From an algorithm giving a symbolic description of a proposition:

* `Transfer.decide` gives an algorithm deciding its truth over ℂ (for this,
  the input algorithm can be purely over ℂ, not uniform in worlds).
* `Transfer.emb` transfers to any ACF receiving a map of qbar.
* `Transfer.spread` computes a bound for transfer also to residue fields.

There is also a countable saturation result over ℂ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.ACF

open Effective Arith.Local MumfordTate.J Matrix

/-- Residue world: use reduction to interpret the constants (outside the
valuation ring, arbitrarily). -/
abbrev World.residue (p : Nat.Primes) (ι : qbar →+* Qpbar p) : World :=
  { K := kbar p, ι := fun x => reduce p (ι x) }

class Transfer : Prop where
  decide : Can (ALL P : Prop,
    desc World.complex P ⟶ₑ getE P)
  decide_alg : Can (ALL P : Prop,
    desc World.alg P ⟶ₑ getE P)
  emb {K : Type} [Field K] [IsAlgClosed K] (P : World → Prop) (ι : qbar →+* K) :
    Can (describe P) → (P World.complex ↔ P (World.emb ι))
  spread : Can (ALL P : World → Prop, describe P ⟶ₑ
    FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι, P World.complex ↔ P (World.residue p ι))
  compactness_on {X : Type} [SRep World.complex X] (s : Set X) (P : ℕ → X → Prop)
    (hx : Can (presentSub (w := World.complex) s))
    (hp : ∀ i, Can (ALL (Γ : Scene World.complex) (x : X),
      arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (P i x)))
    (hmono : ∀ i j, i ≤ j → ∀ x ∈ s, P i x → P j x)
    (hcov : ∀ x ∈ s, ∃ i, P i x) :
    ∃ i, ∀ x ∈ s, P i x
  spread_int : Can (INPUT l : List qbar,
    FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
      ∀ ι : qbar →+* Qpbar p, ∀ x ∈ l, ‖ι x‖ ≤ 1)
  spread_gl : Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n],
    finData n ⟶ₑ INPUT l : List (GL n qbar),
      FIND b : ℕ, ∀ p : Nat.Primes, b < p.val →
        ∀ ι : qbar →+* Qpbar p, ∀ x ∈ l, IsInt (GeneralLinearGroup.map ι x))

lemma Transfer.alg [Transfer] (P : World → Prop) :
    Can (describe P) → (P World.complex ↔ P World.alg) :=
  Transfer.emb P (RingHom.id qbar)

lemma Transfer.compactness [Transfer] {X : Type} [SRep World.complex X] (P : ℕ → X → Prop)
    (hx : Can (present World.complex X))
    (hp : ∀ i, Can (ALL (Γ : Scene World.complex) (x : X),
      arity Γ ⟶ₑ sd Γ x ⟶ₑ sd Γ (P i x)))
    (hmono : Monotone P)
    (hcov : ∀ x, ∃ i, P i x) :
    ∃ i, ∀ x, P i x := by
  simpa using compactness_on Set.univ P hx hp (fun _ _ h x _ => hmono h x)
    (fun x _ => hcov x)

/-- Make a unit out of a pair, with fallback. -/
def makeUnit {M : Type*} [Monoid M] (x y : M) : Mˣ :=
  open Classical in
  if h : x * y = 1 ∧ y * x = 1 then ⟨x, y, h.1, h.2⟩ else 1

@[simp] lemma makeUnit_val {M : Type*} [Monoid M] (x : Mˣ) :
    makeUnit x.val (x⁻¹).val = x := dite_eq_left ⟨x.val_inv, x.inv_val⟩

namespace World

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Apply the interpretation map entrywise, with fallback. -/
def gl (w : World) (x : GL n qbar) : GL n w.K :=
  makeUnit (x.val.map w.ι) ((x⁻¹).val.map w.ι)

lemma gl_emb {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) (x : GL n qbar) :
    (emb ι).gl x = GeneralLinearGroup.map ι x :=
  makeUnit_val (GeneralLinearGroup.map ι x)

lemma gl_complex (x : GL n qbar) :
    complex.gl x = GeneralLinearGroup.map (algebraMap qbar ℂ) x :=
  gl_emb (algebraMap qbar ℂ) x

lemma gl_alg (x : GL n qbar) :
    alg.gl x = x :=
  gl_emb (RingHom.id _) x

lemma gl_residue {p : Nat.Primes} {ι : qbar →+* Qpbar p} {x : GL n qbar}
    (hx : IsInt (GeneralLinearGroup.map ι x)) :
    (residue p ι).gl x = reduceGL p (GeneralLinearGroup.map ι x) := by
  let y := reduceGL p (GeneralLinearGroup.map ι x)
  change makeUnit _ _ = y
  refine Eq.trans (congrArg₂ makeUnit ?_ ?_) (makeUnit_val y)
  · ext i j
    exact (glEntries_reduceGL hx (false,i,j)).symm
  · ext i j
    exact (glEntries_reduceGL hx (true,i,j)).symm

end World

end OAI.NumberTheory.Transcendence.ACF
