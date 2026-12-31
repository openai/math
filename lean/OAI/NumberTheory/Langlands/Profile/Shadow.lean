module

public import OAI.NumberTheory.Langlands.Profile.Interaction

/-!
# Closed subgraph of a profile's positive part

`A.shadow` is the closure of the region under A above points where A
is positive. It marks "closed positive steps", allowing general profiles
(Paper 2, e.g. `fc:O11:green`).

We formulate strict inequalities (`A.Covers S`) on these compact sets,
including the compositions of such regions in the semidirect product
of time group and heights. For instance
`E.Covers (grow A.shadow U.shadow)` expresses the hypothesis
of `fc:O9:erosion` exactly; E itself is evaluated pointwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile
open TimeGroup Set

variable {G : Type*}

def rise [Mul G] (p q : TimeGroup G × ℝ) : TimeGroup G × ℝ :=
  (p.1 * q.1, p.2 + q.2 / scale p.1)

def grow [Mul G] (S T : Set (TimeGroup G × ℝ)) : Set (TimeGroup G × ℝ) :=
  image2 rise S T

def reflect [Inv G] (p : TimeGroup G × ℝ) : TimeGroup G × ℝ :=
  (p.1⁻¹, scale p.1 * p.2)

/-- Maximum height in a compact region at one address, or zero. -/
def roof (S : Set (TimeGroup G × ℝ)) (x : TimeGroup G) : ℝ :=
  sSup (insert 0 {h | (x, h) ∈ S})

variable [TopologicalSpace G] [MeasurableSpace G]

def subgraph (A : Profile G) : Set (TimeGroup G × ℝ) :=
  {p | 0 < A p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ A p.1}

def shadow (A : Profile G) : Set (TimeGroup G × ℝ) :=
  closure A.subgraph
def Covers (A : Profile G) (S : Set (TimeGroup G × ℝ)) : Prop :=
  ∀ p ∈ S, p.2 < A p.1

theorem shadow_mem {A : Profile G} {x} (hx : 0 < A x) :
    (x, A x) ∈ A.shadow := subset_closure (s := A.subgraph) ⟨hx, hx.le, le_rfl⟩

theorem covers_grow [Mul G] (E : Profile G) (S T) :
    E.Covers (grow S T) ↔
    ∀ p ∈ S, ∀ q ∈ T, p.2 + q.2 / scale p.1 < E (p.1 * q.1) :=
  forall_mem_image2

variable [Group G] [IsTopologicalGroup G] [BorelSpace G]

/-- Closed positive upper-contact region for the pair.
At address z this tests the heights
`R(a) * (A(a) + B(b))` over b=az on closed positive steps. -/
def upper (A B : Profile G) : Set (TimeGroup G × ℝ) :=
  grow A.adjoint.shadow B.shadow

end OAI.NumberTheory.Langlands.Profile
