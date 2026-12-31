module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow

/-!
# Scalar interfaces for escape and toric forcing

These are specifications targeting escape at one slot in aligned order.
Given a potential satisfying certain tests (`Admissibility`, intended
weak Jensen inequalities on controlled meromorphic arcs, to be
specified separately), and input label and string in a fixed tier,

* `anchor` targets a relabel and a low output in any sufficiently
  small positive-depth box of the standard node, with price proportional to
  depth (hence can extrapolate at that slope for that relabel). The
  measuring baseline is also preserved.
* Two stencil variants (`test` and `torus`) allow a choice among
  finitely many geometric centers, ensuring an arbitrarily small
  slope there, hence robust outputs of price at most ε times depth
  at all sufficiently large depths (even on changed centers agreeing through
  a fixed depth). All centers share some fixed positive depth with the
  standard one, and the second variant uses exclusively CM centers.
  Its additional tag hypothesis is imposed only to a *fixed* depth.
  Relabeling absorbs the congruence freedom in the choice of torus basis.

Throughout, relabels are by the local marking group J, and costs add to a
baseline defined at reduction (thus ≤ input value). Compact enlargements
needed for the tests and relabels depend only on the input tier (not the
price/slack), while prices and geometric templates do not depend on the tier.
No labels are part of the templates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace Rig

abbrev levels (S : FieldSetup F) : CompactExhaustion (AutoSpace S.n F) := CompactExhaustion.choice _

variable (a : l.Rig)

/-- A potential. -/
abbrev U (z) := AutoSpace S.n F → a.String z → ℝ

/-- The geometric-testing condition as a parameter. -/
structure Admissibility where
  /-- Tests of tier and dock allowance `k`, pole through `r`, cost rate `C`. -/
  tests {z} (u : a.U z) (k : ℕ) (r C : ℝ) : Prop

variable {a} {z : S.Timbre p}

def bass (u : a.U z) (d : AutoSpace S.n F) (x : a.String z) : ℝ :=
  sInf (u d '' {y | ∃ t > 0, Synch t x y})

/-- Output label is a legitimate change of marking, with bass preserved. -/
structure Relabel (u : a.U z) (d : AutoSpace S.n F) (x : a.String z)
    (m : ℕ) (e : AutoSpace S.n F) : Prop where
  tier : e ∈ levels S m
  via : ∃ j : l.J, e = l.view d (1,j,1)
  bass_le : bass u d x ≤ u d x
  bass_eq : bass u e (a.center z) = bass u d x

/-- Recovery at depth t with given cost rate, uniformly at all larger
depths and regardless of the continuation of the given center. -/
def Low (u : a.U z) (d : AutoSpace S.n F) (x : a.String z) (m : ℕ)
    (center : a.String z) (t price : ℝ) : Prop :=
  ∃ e, Relabel u d x m e ∧ ∀ D ≥ t, ∀ y : a.String z, Synch t center y →
    ∃ x', Synch D y x' ∧ u e x' ≤ bass u d x + price * D

/-- Tested over some positive pole range. -/
def Good (adm : a.Admissibility) (u : a.U z) (k : ℕ) (C : ℝ) : Prop :=
  ∃ r > (0 : ℝ), adm.tests u k r C

/-- A plan of finite requests, uniform in tier enlargement E,
for tags satisfying `P`. -/
structure Stencil (adm : a.Admissibility) (E : ℕ → ℕ)
    (C price t h : ℝ) (P : S.Timbre p → Prop) (list : Set a.Channel) : Prop where
  finite : list.Finite
  near {z : S.Timbre p} (hz : P z) (c : a.Channel) (hc : c ∈ list) :
    Synch h (a.center z) (c.y z)
  low {z : S.Timbre p} (hz : P z) (k : ℕ) (u : a.U z) (hu : Good adm u (E k) C)
    (d) (hd : d ∈ levels S k) (x : a.String z) (hx : x.Bounded k) :
    ∃ c ∈ list, Low u d x (E k) (c.y z) t price

def Clear (d : ℝ) (z : S.Timbre p) : Prop :=
  TagSynch d z (fun _ => Tag.residual ..)

/-- The local escape properties. -/
structure Escape (adm : a.Admissibility) (E : ℕ → ℕ) : Prop where
  anchor {C} (hC : 0 ≤ C) : ∃ L > 0, ∀ {z} (k : ℕ) (u : a.U z),
    Good adm u (E k) C → ∀ d ∈ levels S k, ∀ x : a.String z, x.Bounded k →
      ∀ t > 0, Low u d x (E k) (a.center z) t L

  test {C price} (hC : 0 ≤ C) (hp : 0 < price) (h : ℝ) (hh : 0 < h) :
    ∃ t > 0, ∃ list, Stencil adm E C price t h (Clear (4*h)) list

  torus {C price} (hC : 0 ≤ C) (hp : 0 < price) {z₀ β}
    (hl : (a.cue z₀).Lit a.active β) :
    ∃ t > 0, ∃ B : Set (Stave S.aux ℤ), B.Finite ∧
      Stencil adm E C price t (Real.log p.val) (fun z => TagSynch t z z₀) (a.toric '' B)
