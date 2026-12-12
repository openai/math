module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectionGenerators
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Tower

/-!
# The block data, before Hodge structures

Syntax for *Arithmetic estimates* H, §10. Over `A`, a punctured affine line
with arithmetic finite levels. And an archimedean
family (`MarkedLines`) over `T`, with integral system and generators.
Use the coordinate *relative to the arc center* — i.e. all the holes and
the auxiliary section in this coordinate are the corresponding
differences if starting with an absolute coordinate.

For H, we don't insist on a global map from `T` to complex
points of Spec `A`. We can give the comparison for individual
fibers. Thus in particular one can use different affine charts
on the arithmetic vs archimedean side.

`ShownOn`: chart comparison on a part (maybe a singleton) of `T`.
`MatchesFrame`: arithmetic sections agree with integral generators
in that comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems Matrix

variable [Digit]

structure UnmarkedBlock (A : Type) [CommRing A] (T : Type) [TopologicalSpace T] where
  I : Type
  [eqI : DecidableEq I]
  [finiteI : Fintype I]
  C : PuncturedLineData A
  tower : Tower I C.B
  P : MarkedLines T
  brass : MarkedBlock P I
  hole : C.holes → T → ℂ
  hyper : C.large
  cont (d) : Continuous (hole d)
  disjoint (t) : Function.Injective (fun d => hole d t)
  centered (d t) : hole d t = 0 ↔ d.1 = 0
  puncturedLine (t z) : z ∈ P.U t ↔ ∀ d, z ≠ hole d t

attribute [instance] UnmarkedBlock.eqI UnmarkedBlock.finiteI

namespace UnmarkedBlock

variable {A : Type} [CommRing A] {T : Type} [TopologicalSpace T] (F : UnmarkedBlock A T)

theorem punctured : F.P.Punctured := by
  have : Nontrivial (F.C.holes : Type) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; exact F.hyper)
  exact ⟨_, inferInstance, this, F.hole, F.cont, F.disjoint, F.puncturedLine⟩

abbrev group (n : ℕ) := GL F.I (DigitRing n)
abbrev levels (n : ℕ) := F.tower.T n

def baseMap (n : ℕ) : A →+* F.levels n :=
  (algebraMap F.C.B _).comp (algebraMap A _)
def coord (n : ℕ) : F.levels n :=
  algebraMap F.C.B _ F.C.w

/-- Frame over given base point and line coordinate. -/
structure Lies {n : ℕ} {R : Type*} [CommRing R]
    (p : F.levels n →+* R) (x : A →+* R) (z : R) : Prop where
  base (r) : p (F.baseMap n r) = x r
  val : p (F.coord n) = z

/-- Comparison over markings. Only constrained in the specified region. -/
abbrev Frames := ∀ n, F.P.Y → F.levels n →+* ℂ

def turn (n : ℕ) (y z : F.P.Y) (p : F.P.co y = F.P.co z) : F.group n :=
  GeneralLinearGroup.map (Int.castRingHom (DigitRing n)) (F.brass.change y z p)

structure ShownOn (s : Set T) (loc : T → A →+* ℂ) (fr : F.Frames) : Prop where
  hole (d t) (h : t ∈ s) : loc t d.1 = F.hole d t
  aux (t) (h : t ∈ s) : loc t F.C.aux = F.P.aux t
  lies (n y) (h : F.P.base y ∈ s) : F.Lies (fr n y) (loc (F.P.base y)) (F.P.z y)
  cont (n r) : ContinuousOn (fun y => fr n y r) (F.P.base ⁻¹' s)
  change (n y z p) (h : F.P.base y ∈ s) :
    (F.levels n).push (F.turn n y z p) (fr n y) = fr n z
  lower {m n : ℕ} (l : m ≤ n) (y) (h : F.P.base y ∈ s) :
    (fr n y).comp (F.tower.lower l).ψ = fr m y

/-- For each frame at the auxiliary section, specified vectors, in frame coordinates. -/
abbrev Notes :=
  ∀ n, (F.levels n →+* qbar) → F.brass.gen.Name → F.I → DigitRing n

def MatchesFrame (v : F.Notes) (b : A →+* qbar) (σ : qbar →+* ℂ) (t : T) (fr : F.Frames) : Prop :=
  ∀ n p, F.Lies p b (b F.C.aux) → ∀ g y, F.P.base y = t → y ∈ F.P.landing →
    (F.levels n).push g (σ.comp p) = fr n y →
    ∀ i, g.val *ᵥ (v n p i) = fun a => (F.brass.gen.note i y a : DigitRing n)

end UnmarkedBlock
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
