module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Cusp
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Markings on finite covers

A station can read both de Rham coordinates (`Core`) and torsion labels.
Here we specify the flat and formal data for the latter.

* `Mark`: Any rational cover, with a monodromy-equivariant labelling of
  geometric sheets by vectors mod `n`, and a partition by cusp idempotents
  encoding the value of the reader applied to the label. (It suffices to
  assume idempotence entry by entry; orthogonality and completeness are
  implicit via the archimedean condition.) Each individual idempotent has
  coefficients of bounded global denominators; no uniform bound as `n`
  varies is required. Used with growing covers for B too.
* `Level`: A full bijective set of labels, also marked by Galois action
  on the label tops (in the sense specified below). Used when levels are
  fixed and jet lengths go to infinity, with raised levels for E/D and
  good-reduction levels for F.

Conventions:

* Reader marking test uses the (arbitrary) choice `Cover.basis`.
* Series evaluation via `HasSum` is at our single complex embedding;
  calculations are arranged over ℚ as far as possible.
* Only `ℚ` covers here; in particular, in E/D, instead of starting with
  separate label covers we can split one rational test, conjugating just
  blocks and labels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves Matrix Path.Homotopic.Quotient
open scoped LaurentSeries

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

namespace Base

variable (B : Base) (A : Cover B.line)

abbrev Fiber (x : B.plane) := A.Fiber (algebraMap ℚ ℂ) x

/-- Sheets at the reference point. -/
abbrev Sheet := B.Fiber A B.anchor

/-- `s'` is reachable from `s` along a path above `p`. -/
def Along {x y : B.plane} (p : Path x y) (s : B.Fiber A x) (s' : B.Fiber A y) : Prop :=
  ∃ q : Path s.val s'.val, ∀ t, A.z (q t) = (p t:ℂ)

end Base

namespace FlatData

variable (C : FlatData T F)

/-- Monodromy modulo `n`. -/
abbrev Mn (n : ℕ) (p : C.Loop) : GL (F ⊕ T) (ZMod n) :=
  GeneralLinearGroup.map (algebraMap ℤ (ZMod n)) (C.M p)

/-- Reader modulo `n`. -/
def readMod {n : ℕ} (v : F ⊕ T → ZMod n) : ZMod n :=
  (fun i => (C.R i : ZMod n)) ⬝ᵥ v

end FlatData

/-- At a punctured point, the series in an idempotent converge, giving
the specified value on a sheet. -/
def HasValue (B : Base) {A : Cover B.line} (j : A.Cusp)
    {x : B.plane} (s : B.Fiber A x) (v : ℂ) : Prop :=
  ∃ c : Fin A.deg → ℂ,
    (∀ i, HasSum (fun l : ℤ => (↑((j.coord A.basis i).coeff l) : ℂ) * (x:ℂ) ^ l) (c i)) ∧
    ∑ i, c i * s.val (A.basis i) = v

/-- Marking of a cover at a fixed positive torsion order.
Labels here include the bottom coordinates. -/
structure Mark (C : Core T F) (n : ℕ) [NeZero n] (A : Cover C.line) where
  label : C.Sheet A → F ⊕ T → ZMod n
  label_mon (p : Path C.anchor C.anchor) (s s' : C.Sheet A) :
    C.Along A p s s' → label s' = (C.Mn n (mk p)).val *ᵥ label s
  J : ZMod n → A.Cusp
  J_idem (r) : IsIdempotentElem (J r)
  J_denom (r i) : LaurentSeries.HasDenom ((J r).coord A.basis i)
  J_arch (r) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (x : C.plane), ‖(x:ℂ)‖ < δ →
    ∀ p : Path C.anchor x, C.InCusp p →
    ∀ (s : C.Sheet A) (s' : C.Fiber A x), C.Along A p s s' →
      HasValue C.toBase (J r) s' (if C.readMod (label s) = r then 1 else 0)

def Mark.top {C : Core T F} {n : ℕ} [NeZero n] {A : Cover C.line}
    (m : Mark C n A) (s : C.Sheet A) : T → ZMod n :=
  fun i => m.label s (.inr i)

/-- Action on top torsion labels. -/
def labAct (ρ : GQ →* GL T ZHat) (σ : GQ) {n : ℕ} [NeZero n]
    (u : T → ZMod n) : T → ZMod n :=
  (GeneralLinearGroup.map (ZHat.mod n) (ρ σ)).val *ᵥ u

/-- A full level. The map `η` is an equivariant numbering of the labels
by distinct algebraic numbers. `separator` realizes this numbering
as a regular function on the cover. -/
structure Level (C : Core T F) (ρ : GQ →* GL T ZHat) (n : ℕ) [NeZero n] where
  A : Cover C.line
  mark : Mark C n A
  bijective : Function.Bijective mark.label
  η : (T → ZMod n) → qbar
  η_injective : Function.Injective η
  η_eqv (σ : GQ) (u : T → ZMod n) : η (labAct ρ σ u) = σ (η u)
  separator : A
  integral : IsIntegral ℚ separator
  separates (s : C.Sheet A) : s.val separator = ↑(η (mark.top s))

def AllLevels (C : Core T F) (ρ : GQ →* GL T ZHat) : Prop :=
  ∀ (n : ℕ) [NeZero n], Nonempty (Level C ρ n)

end OAI.NumberTheory.Transcendence.MumfordTate.L
