module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Spec
public import OAI.NumberTheory.Transcendence.Groups.Root.PiSpec

/-!
# Lattice characterization of the maximal Hodge cover

Reconciles the two characterizations: image of π₁, and maximality
among connected covers lifting the Hodge cocharacter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]
variable {G : Subgroup (GL n ℂ)} {μ : ℂˣ → GL n ℂ}

/-- A connected central isogeny over ℚ (centrality automatic). -/
structure RationalCover {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)} (p : H →* G) : Prop extends Root.Isogeny p where
  defined : DefinedOver ℚ (SetLike.coe H)
  rational : RationalOn ℚ (fun x => (p x).val)

structure PiCoverage (G : Subgroup (GL n ℂ)) (μ : ℂˣ → GL n ℂ) : Prop where
  frame : Nonempty (Root.Frame G)
  existsCover :
    ∃ (d : ℕ) (H : Subgroup (GL (Fin d) ℂ)) (π : H →* GL n ℂ), MaxHodgeCover G μ π
  exact
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)} {π : H →* GL n ℂ}
    (h : MaxHodgeCover G μ π) (F : Root.Frame G) :
    ∃ p : H →* G, G.subtype.comp p = π ∧ RationalCover p ∧ F.Exact p μ
  criterion
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)} {p : H →* G} (hp : RationalCover p)
    (F : Root.Frame G) (E : Root.Frame H)
    (f : E.PiOne →+ F.PiOne) (hf : F.IsPiMap p E f) :
    MaxHodgeCover G μ (G.subtype.comp p) ↔ f.range = F.dGroup μ
  maximal (F : Root.Frame G) : HodgeMaximal G μ ↔ F.dGroup μ = ⊤
  finite (F : Root.Frame G) : Finite (F.Bound μ)

class PiCoverageTheory : Prop where
  general {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {μ : ℂˣ → GL n ℂ}
    (hg : Root.Generates G μ) : PiCoverage G μ
  mhs {n : Type} [DecidableEq n] [Fintype n]
    {K : IntermediateField ℚ ℂ} {I : Type}
    {X : RSys K I n} {h : HT → I} (hx : X.IsMHS h) :
    PiCoverage (X.mt h) (fun t => X.T (h (t,1)))

end OAI.NumberTheory.Transcendence.MumfordTate.J
