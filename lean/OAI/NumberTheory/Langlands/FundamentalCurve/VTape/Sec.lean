module

public import OAI.NumberTheory.Langlands.Ctx.Context
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelSection
public import OAI.NumberTheory.Langlands.LProfile

/-!
# Raw many-tape volumes

Placements used for actual section subobjects `sec`:
* A tensor tree `x : Ctx R.Bundle` is evaluated as the bundle `x.space`.
* A seat `t.Seat x` is a single tape vertex placed at one leaf of `x`, or blank.
* For a finite set of vertices `S : Finset ι`, we consider assignments
  `p : ι → t.Seat x`, extended arbitrarily away from `S`.
* `t.Whole S p w` if this places vertices bijectively and with the specified widths.
* `t.sec S p P : x.space.Cut` imposes all edge constraints (with profiles `P`).
  Also `t.tests S p A` for individual vertex constraints (kernels for profiles `A`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

structure VTape (R : Arith) (G : Type) [TopologicalSpace G] [MeasurableSpace G] where
  k : KernelSource R G
  {places : PrimePlaces R}
  s : Sample places G

namespace VTape

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G] (t : VTape R G)

variable {x y : Ctx R.Bundle} {ι : Type}

abbrev leaf (u : ℝ) : Ctx R.Bundle := .leaf (t.k.T u)

/-- One (optionally blank) vertex. -/
inductive Seat (x : Ctx R.Bundle)
  | blank
  | put {u : ℝ} (hu : 0 ≤ u) (e : (t.leaf u).Emb x)

variable {t} in
def Seat.map (e : x.Emb y) : t.Seat x → t.Seat y
  | blank => .blank
  | put hu f => .put hu (f.trans e)

variable {t} in
def Seat.pos : t.Seat x → Option x.pos
  | blank => none
  | put _ e => some (e ())

def last {u : ℝ} (hu : 0 ≤ u) (x : Ctx R.Bundle) : t.Seat (x.pair (t.leaf u)) :=
  .put hu (.inr ..)

open Classical in
/-- Place one additional vertex after existing ones. -/
def snoc (p : ι → t.Seat x) (i : ι) {u : ℝ} (hu : 0 ≤ u) :
    ι → t.Seat (x.pair (t.leaf u)) :=
  fun j => if j = i then t.last hu x else (p j).map (.inl ..)

/-- Places tensor legs bijectively, with slot widths `w`. -/
structure Whole (S : Finset ι) (p : ι → t.Seat x) (w : ι → ℝ) : Prop where
  at_eq : ∀ i ∈ S, ∃ h : 0 ≤ w i, ∃ e, p i = .put h e
  inj : Set.InjOn (fun i => (p i).pos) S
  onto : ∀ j : x.pos, ∃ i ∈ S, (p i).pos = some j

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [Arith.Coherent R]

/-- Kernel for the possibly noncompact profile. -/
def kernel (u : ℝ) (P : LProfile G) : (t.k.T u).Cut :=
  ⨅ T : ℝ, t.k.ker u (P.trunc T)

/-- One diagonal. First argument is *target* (kernel), second source. -/
def diagonal (v u : ℝ) (P : LProfile G) :
    ((t.k.T v).tensor (t.k.T u)).Cut :=
  t.k.sections t.s u (t.k.T v) (t.kernel v P)

def test : t.Seat x → LProfile G → x.space.Cut
  | .put _ e, P => e.insertA (fun A => A) (t.kernel _ P)
  | .blank, _ => ⊤

open Classical in
/-- Edge from first vertex to second imposes kernel constraint on second vertex. -/
def edge : t.Seat x → t.Seat x → LProfile G → x.space.Cut
  | .put _ e, .put _ f, P =>
    if h : f.Disjoint e then (f.join e h).insertA (fun A => A) (t.diagonal _ _ P) else ⊤
  | _, _, _ => ⊤

def tests (S : Finset ι) (p : ι → t.Seat x) (A : ι → LProfile G) : x.space.Cut :=
  S.inf fun i => t.test (p i) (A i)

/-- Sections for profiles assigned to directed edges. -/
def sec (S : Finset ι) (p : ι → t.Seat x) (P : ι → ι → LProfile G) : x.space.Cut :=
  S.inf fun i => S.inf fun j => t.edge (p i) (p j) (P i j)

/-- Pair symmetry convention, including zero diagonal. -/
structure SymEdges (S : Finset ι) (P : ι → ι → LProfile G) : Prop where
  rev : ∀ i ∈ S, ∀ j ∈ S, (P i j).rev = P j i
  diag : ∀ i ∈ S, P i i = 0

open Classical in
/-- Normalized rank, zero if any width is negative. -/
def rank (S : Finset ι) (w : ι → ℝ) (P : ι → ι → LProfile G) : ℝ :=
  if h : ∃ r : ℝ, ∃ x : Ctx R.Bundle, ∃ p : ι → t.Seat x, t.Whole S p w ∧
    rk (t.sec S p P) / t.k.mult ^ S.card = r
  then h.choose else 0

/-- Edge costs in width at the source. -/
def cost (S : Finset ι) (P : ι → ι → LProfile G) (i : ι) : ℝ :=
  ∑ j ∈ S, (P i j).moment

/-- Rank in effective-width coordinates. -/
def vol (S : Finset ι) (k : ι → ℝ) (P : ι → ι → LProfile G) : ℝ :=
  t.rank S (k + cost S P) P

end VTape

end OAI.NumberTheory.Langlands.FundamentalCurve
