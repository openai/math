module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Scale.Balance
public import OAI.NumberTheory.Langlands.Profile.Edge

/-!
# Filtration balance

The rank argument in Lemma transfer:filtrations of Paper 1, for profiles and even
non-strict valuations. One-sided thin estimates suffice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

variable {S M : Type*} [Lattice S] [Lattice M]

open Profile Filter Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

/-- A decreasing family of cuts indexed by profiles admitting local refinement. -/
structure Flag (G S : Type*) [TopologicalSpace G] [MeasurableSpace G] [Preorder S] where
  F : Profile G → S
  D : Profile G → Prop
  splits : Splits D
  anti : ∀ ⦃a b⦄, D a → D b → a ≤ b → F b ≤ F a

variable (C : Scale S M) (x : M) (y : TimeGroup G → M) (A : Flag G S)

/-- One-way approximation on small increments, relative to grade length. -/
def Approx : Prop :=
  ∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in edge A.D z,
    C.r.gap (C.gr (A.F i.2) (A.F i.1) x) (C.gr (A.F i.2) (A.F i.1) (y z)) ≤
      ε * (C.s (A.F i.1) - C.s (A.F i.2))

variable {C x y A} {a b : Profile G}

theorem le_zero_of_mul {r s : ℝ} (h : ∀ ε : ℝ, 0 < ε → r ≤ ε * s) : r ≤ 0 := by
  have ht : Tendsto (· * s) (𝓝[>] 0) (𝓝 0) := by
    have t : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using t.mul_const s
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono h)

variable [IsModularLattice M] [Nonempty G]

theorem Approx.bound (h : Approx C x y A) (hy : ∀ z, C.Flat (y z))
    (ha : A.D a) (hb : A.D b) (hab : a ≤ b) : C.Bound x (A.F b) (A.F a) 0 := by
  intro u hbu hua
  apply le_zero_of_mul (s := C.s (A.F a) - C.s (A.F b))
  intro ε hε
  refine A.splits.induction_edge (fun a b =>
    C.Bound x (A.F b) (A.F a) (ε * (C.s (A.F a) - C.s (A.F b)))) ?_ ?_ ha hb hab u hbu hua
  · intro a b c ha hb hc hab hbc f g
    rw [show C.s (A.F a) - C.s (A.F c) =
      (C.s (A.F b) - C.s (A.F c)) + (C.s (A.F a) - C.s (A.F b)) by ring, mul_add]
    exact g.add (A.anti hb hc hbc) (A.anti ha hb hab) f
  · intro z
    exact (h z ε hε).mono (fun _ => C.bound_gap (hy z))

theorem Approx.mono (h : Approx C x y A) (hy : ∀ z, C.Flat (y z))
    (ha : A.D a) (hb : A.D b) (hab : a ≤ b) : C.pot x (A.F a) ≤ C.pot x (A.F b) :=
  sub_nonpos.mp (h.bound hy ha hb hab _ (A.anti ha hb hab) le_rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
