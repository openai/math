module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Lift
public import OAI.NumberTheory.Langlands.Panel.Session.SessionEval
public import OAI.NumberTheory.Langlands.SessionFrame
public import OAI.NumberTheory.Langlands.Panel.EvalTools

/-!
# A trial of the smooth argument

Finite geometric input record; contradictory for small enough ε.
Rates already encoded in books. The cost of a reading is its energy
at unit length. ε covers all negligibilities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open RankMotion Panel
open scoped Ac

/-- A row of the near diagram. -/
structure Rail {C : Ac.{0}} [Abel C] [Measured C] (X : C) where
  ι : Type
  [finite : Fintype ι]
  map : Layout X ι

attribute [instance] Rail.finite

structure Lap {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    (ε : ℝ) (L H : Rail X) where
  map : Layout X (L.ι × H.ι)
  small : map.defect (len C) ≤ ε
  fst : map.Refines (len C) L.map Prod.fst ε
  snd : map.Refines (len C) H.map Prod.snd ε

/-- Rank motion samplers. -/
structure Motion {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    (Ω : Type) (ε : ℝ) {I : Type} (L : I → Rail X) where
  ι : Type
  [finite : Fintype ι]
  G : Type
  [add : Add G]
  σ : G → Equiv.Perm Ω
  v : ι → Sb X
  μ : FinLaw (ι → G)
  ν : FinLaw (ι → G)
  t : ℝ
  small : t ≤ ε
  close : Close t v μ ν
  slot : ∀ i, (L i).ι ↪ ι
  rep (i) : (L i).map.Represents (v ∘ slot i)
  kick : ∀ i, (L i).ι → G → Reading Ω
  shift (i a g h) : (kick i a g).comap (σ h) = kick i a (g+h)

attribute [instance] Motion.finite Motion.add

/-- Endpoint comparison: samples are low-traffic neighbors of their
target readings, after turning by a common permutation on each
block of a single near high row. -/
def Meets {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    {Ω Ξ : Type} {ε : ℝ} {I : Type}
    (r : ℝ) {L : I → Rail X} (H : Rail X) (E : ∀ i, Lap ε (L i) H)
    (M : Motion (Ω × Ξ) ε L) (p : FinLaw (M.ι → M.G))
    (x : ∀ i, (L i).ι → Reading Ω) :=
  ∃ turn : H.ι → Equiv.Perm (Ω × Ξ),
    ∀ s ∈ p.support, ∀ i a c, 0 < rk ((E i).map.split.block (a, c)) →
      r * (((M.kick i a (s (M.slot i a))).comap (turn c)).toll ((x i a).prod ⊥)) ≤ ε

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (I J : Type) [Fintype I] [Fintype J]

structure FrameSlide {C : Ac.{0}} [Abel C] [Measured C] {X : C}
    {Ω : Type} [Finite Ω] {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D]
    {ι : Type} [Fintype ι]
    (ε : ℝ) (P : Panel Ω C D) (dir : StairSide) (L : ι → Rail X)
    (v : ∀ i, (L i).ι → BookPoint Ω) (aux : BookPoint Ω) where
  n : ℕ
  s : Stripe Ω (Unit → ι → Word K n)
  k : ℕ
  d : ∀ i, (L i).ι → ι → K
  noise : P.rate * k ≤ ε
  basis : ∃ f : ι → ι → K, ApproxBasis f k ∧
    ∀ i a, dist (d i a) (f i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹
  add (i a Y) : coneAdd (P.book Y (v i a)) (P.book Y (dir.start s).point) =
    P.book Y (s.along dir (Word.redVec n (d i a))).point
  offset (Y) : coneAdd (P.book Y (dir.finish s).point) (P.book Y aux) =
    P.book Y (dir.start s).point

/--
Two frames with motion.

* The moving readings use an active alphabet `Ω` and
  a passive register `Ξ`. The latter is dropped at endpoints.
* Initial negative points of an I-indexed family are nearly orthogonal
  to readings in a J-indexed line frame plus a global guard.
* Final negative points form a cohyperplane frame.

`b` cost of one negative point. `B` total initial hole budget.
`A` bound on all energies.
-/
structure Trial (b B A ε : ℝ) where
  Ω : Type
  Ξ : Type
  [finite : Finite Ω]
  [nonempty : Nonempty Ω]
  [finite' : Finite Ξ]
  [nonempty' : Nonempty Ξ]
  p : Bundle (Ω × Ξ)
  norm : len p.C p.X = 1
  rate : p.panel.rate ≤ ε
  cap : p.panel.rate * Real.log (Nat.card (Ω × Ξ)) ≤ A
  sparse : p.panel.Sparse
  low : I → Rail p.X
  high : J → Rail p.X
  cleanLow (i) : (low i).map.defect (len p.C) ≤ ε
  cleanHigh (j) : (high j).map.defect (len p.C) ≤ ε
  edge : ∀ i j, Lap ε (low i) (high j)
  motion : Motion (Ω × Ξ) ε low
  x : ∀ i, (low i).ι → Reading Ω
  y : ∀ i, (low i).ι → Reading Ω
  nearBefore (j) : Meets p.panel.rate (high j) (fun i => edge i j) motion motion.μ x
  nearAfter (j) : Meets p.panel.rate (high j) (fun i => edge i j) motion motion.ν y
  feeBefore (i a) : |p.panel.rate * (x i a).negPoint.energy - b| ≤ ε
  feeAfter (i a) : |p.panel.rate * (y i a).negPoint.energy - b| ≤ ε
  u : ∀ j, (high j).ι → Reading Ω
  z : Reading Ω
  guard (i a) : z ≤ x i a
  cross (i j a c) :
    0 < rk ((edge i j).map.split.block (a, c)) →
    ∀ Y, -(len p.C Y * ε) ≤ pairing (p.panel.left.book Y (u j c).point)
      (p.panel.left.book Y (x i a).negPoint)
  aux : BookPoint Ω
  hole : Reading Ω
  bounded : aux.energy ≤ Real.log (Nat.card Ω)
  budget : p.panel.rate * hole.part.mass ≤ B
  balance (Y) : coneAdd (p.panel.left.book Y z.point)
    (p.panel.left.book Y hole.negPoint) = p.panel.left.book Y aux
  source : FrameSlide K ε p.panel.left .line high (fun j c => (u j c).point) aux
  dest : Reading Ω
  mark : |p.panel.rate * dest.part.mass - Fintype.card I * b| ≤ ε
  target : FrameSlide K ε p.panel.left .col low (fun i a => (y i a).negPoint) dest.point

attribute [instance] Trial.finite Trial.nonempty Trial.finite' Trial.nonempty'

def Barrier (b B A : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ (Trial K I J b B A ε → False)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
