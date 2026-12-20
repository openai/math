module

public import OAI.NumberTheory.ShaFiniteness.Tape.Theory

/-!
# Folded squares

We use the tie axioms in arity one. Closure under the two
operations of grading by an operator (the kernel and image
steps) will suffice instead of PP closure in all arities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR

variable {D : Script}
variable [TapeTheory]

namespace History

abbrev Active {K : Type} [Field K] [NumberField K] {L : Type*}
    (B : History K L) : Prop :=
  B.At fun v => Unram K v.1

end History

namespace Square

/-- Arity-one realizations, not necessarily on a closed lattice. -/
structure Core (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop where
  adm {X} : Good X → S.tape.Adm X
  bot : Good ⊥
  top : Good ⊤
  grade {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : T.Good D.n) :
    Good (X ⊓ (S.tape.act T).comap Y) ∧ Good ((S.tape.act T).map X ⊔ Y)
  show_grade (s) {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : T.Good D.n) :
    view s (X ⊓ (S.tape.act T).comap Y) =
      view s X ⊓ ((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X ⊔ Y) =
      ((S.slot s).vert T).map (view s X) ⊔ view s Y
  split (s) {X} : Good X → (S.slot s).Split (view s X)
  len_branch (s σ) {X} : Good X →
    len ((S.slot s).branch σ (view s X)) = s.val.width / D.g * len X
  cal_branch (s σ) {X} : Good X →
    (S.slot s).Cal ((S.slot s).branch σ (view s X))

structure Kernel (S : Square D) (Good : S.tape.Cut → Prop) : Prop where
  ev_kernel {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    len (S.tape.sol B w ⊓ (S.ev s w).ker) =
      len (S.tape.sol B (w - s.val.width))

/-- Criterion to check tie on a dense sublattice. -/
structure Dense (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends S.Core Good view, S.Kernel Good where
  small {X} : Good X → S.tape.Small X
  hits {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ X, Good X ∧ S.tape.Opt B w X ∧ ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ view s X

structure Tie (S : Square D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends S.Core Good view, S.Kernel Good where
  closed : IsClosed {X | Good X}
  dense {X} : Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

end Square

/-- A folded square. -/
structure FS (D : Script) [TapeTheory] extends Square D where
  Good : toSquare.tape.Cut → Prop
  view : ∀ s, toSquare.tape.Cut → (slot s).obj.Cut
  tie : toSquare.Tie Good view

namespace FS

variable (S : FS D)

structure Fine (X : S.tape.Cut) : Prop where
  good : S.Good X
  small : S.tape.Small X

structure Valid (B : S.tape.Hist) : Prop where
  active : B.Active
  fine : B.On S.Fine

end FS
end OAI.NumberTheory.ShaFiniteness
