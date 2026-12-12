module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Convex

/-!
# Boundary conditions for lifts of meromorphic disks

A test arc has meromorphic affine coordinates and a continuous lift in
the logarithmic variable. Admissibility requires compatible monodromy
and an admissible boundary condition for every such arc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
open Matrix Filter Groups Monodromy
open scoped Topology

variable {n : Type} [DecidableEq n] [Fintype n]

namespace BoundaryDisk

/-- High in the log coordinate. -/
def highIm : Filter ℂ := comap Complex.im atTop

/-- Monodromy parameter. -/
def diskParameter : ℂ → ℂ := qCover 1

/-- Test: continuous lift over a meromorphic-coordinate disk. -/
def Test {T B : Type*} [TopologicalSpace T] (x : T → B → ℂ) (u : ℂ → T) : Prop :=
  (∀ᶠ z in highIm, ContinuousAt u z) ∧
    ∃ f : ℂ → B → ℂ, (∀ i, MeromorphicAt (fun a => f a i) 0) ∧
      ∀ᶠ z in highIm, x (u z) = f (diskParameter z)

/-- Transition data in log coordinate. -/
structure LiftData (X : ℂ → RSys ⊤ HT n) (W : Fil n) (t : GL n ℂ) : Prop where
  fiber : ∀ᶠ z in highIm, (X z).IsMHS id
  weight : ∀ᶠ z in highIm, (X z).W id = W
  step : ∀ᶠ z in highIm, (X z).IsHom (X (z+1)) t.val
  comparison : ∀ᶠ z in highIm, (X (z+1)).P * t = (X z).P

/-- Certificate on a disk, in log coordinate. -/
def HasBoundaryData (X : ℂ → RSys ⊤ HT n) : Prop :=
  ∃ W t, LiftData X W t ∧ AdmissibleBoundary t.val W (fun z => (X z).F id)

end BoundaryDisk

/-- Certificate on all disk tests. -/
def AdmissibleOnDisks {T B : Type*} [TopologicalSpace T] (x : T → B → ℂ)
    (X : T → RSys ⊤ HT n) : Prop :=
  ∀ u, BoundaryDisk.Test x u → BoundaryDisk.HasBoundaryData (X ∘ u)

namespace BoundaryDisk

variable {T B : Type*}

/-- Nondegenerate (one-line observation also in Inherit.Criterion). -/
instance : NeBot highIm := NeBot.comap_of_range_mem inferInstance (by simp)

lemma tendsto_q : Tendsto diskParameter highIm (𝓝[≠] 0) :=
  Function.Periodic.qParam_tendsto (by positivity)

lemma continuous_q : Continuous diskParameter := Function.Periodic.continuous_qParam

-- See also Five.Gross.Diamond.Realizes q_add; no need for the heavier import.
lemma q_step (z : ℂ) : diskParameter (z+1) = diskParameter z := by
  simpa only [diskParameter, qCover, Function.Periodic.qParam, Nat.cast_one, Complex.ofReal_one,
    div_one, mul_add, mul_one] using Complex.exp_periodic (2 * Real.pi * Complex.I * z)

lemma high_step : Tendsto (fun z => z+1) highIm highIm := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def, highIm] using
    (tendsto_comap : Tendsto Complex.im highIm atTop)

/-- Translating the logarithmic coordinate by a natural number preserves
the limit along increasing imaginary part. -/
lemma tendsto_add_nat_highIm (k : ℕ) :
    Tendsto (fun z : ℂ => z + k) highIm highIm := by
  simp [tendsto_comap_iff, Function.comp_def, highIm, tendsto_comap]

/-- A positive integral dilation preserves the high-imaginary-part filter. -/
lemma tendsto_nat_mul_highIm {d : ℕ} (hd : 0 < d) :
    Tendsto (fun z : ℂ => d * z) highIm highIm := by
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def, highIm] using
    Tendsto.const_mul_atTop (show (0 : ℝ) < d by positivity)
      (tendsto_comap : Tendsto Complex.im highIm atTop)

lemma Test.step [TopologicalSpace T] {x : T → B → ℂ} {u : ℂ → T} (h : Test x u) :
    ∀ᶠ z in highIm, x (u (z+1)) = x (u z) := by
  obtain ⟨_,f,_,e⟩ := h
  filter_upwards [e,high_step.eventually e] with z hz hz'
  rw [hz,hz',q_step]

/-! ## Meromorphic coordinates -/

lemma meromorphic_vector [Fintype B] (f : ℂ → B → ℂ)
    (h : ∀ i, MeromorphicAt (fun a => f a i) 0) :
    MeromorphicAt f 0 := by
  classical
  have repr : f = fun z => ∑ i : B, f z i • (Pi.single i 1 : B → ℂ) := by
    funext z
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  rw [repr]
  exact MeromorphicAt.fun_sum fun i _ => (h i).fun_smul (.const _ _)

/-- Equivalence with admitting projective disk at center, in homogeneous coordinates. -/
lemma meromorphic_iff_projective [Fintype B] (f : ℂ → B → ℂ) :
    (∀ i, MeromorphicAt (fun a => f a i) 0) ↔
      ∃ g : ℂ → Option B → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
        ∀ᶠ a in 𝓝[≠] 0, g a none ≠ 0 ∧ ∀ i, f a i = g a (some i) / g a none := by
  constructor
  · intro h
    let v a (i : Option B) := Option.elim i 1 (f a)
    have m : MeromorphicAt v 0 := meromorphic_vector _ (by
      rintro (_|i)
      · exact .const 1 _
      · exact h i)
    have nz : meromorphicOrderAt v 0 ≠ ⊤ := by
      intro h
      obtain ⟨a,ha⟩ := (meromorphicOrderAt_eq_top_iff.mp h).exists
      exact one_ne_zero (congrFun ha none)
    obtain ⟨g,hg,g0,e⟩ := (meromorphicOrderAt_ne_top_iff m).mp nz
    refine ⟨g,hg,g0,?_⟩
    filter_upwards [e] with a ha
    let r := (a-0) ^ (meromorphicOrderAt v 0).untop₀
    have e₀ : 1 = r * g a none := congrFun ha none
    have hd : g a none ≠ 0 := right_ne_zero_of_mul (e₀ ▸ one_ne_zero)
    refine ⟨hd, fun i => (eq_div_iff hd).mpr ?_⟩
    have e₁ : f a i = r * g a (some i) := congrFun ha (some i)
    rw [e₁, mul_right_comm, ← e₀, one_mul]
  · rintro ⟨g,hg,_,e⟩ i
    have m j := (analyticAt_pi_iff.mp hg j).meromorphicAt
    exact ((m (some i)).div (m none)).congr (e.mono fun a ha => (ha.2 i).symm)

lemma meromorphic_aeval {R : Type*} [CommSemiring R] [Algebra R ℂ] {f : ℂ → B → ℂ}
    (h : ∀ i, MeromorphicAt (fun a => f a i) 0) (p : MvPolynomial B R) :
    MeromorphicAt (fun a => MvPolynomial.aeval (f a) p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp_rw [MvPolynomial.aeval_C]; exact .const _ _
  | add p diskParameter hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (h i)

/-- Regular functions in meromorphic coordinates give meromorphic functions.
The input: a function `v` given on the punctured disk by regular expressions
in the coordinates, i.e. finitely many polynomial fractions `Pᵢ/Dᵢ`,
such that where the denominator is nonzero the expression gives `v`,
and at every point there is some denominator nonzero. -/
lemma meromorphic_regular {I : Type*} [Finite I] {f : ℂ → B → ℂ}
    (h : ∀ i, MeromorphicAt (fun a => f a i) 0) (v : ℂ → ℂ)
    (P D : I → MvPolynomial B ℂ)
    (expr : ∀ i, ∀ᶠ a in 𝓝[≠] 0, MvPolynomial.aeval (f a) (D i) ≠ 0 →
      v a = MvPolynomial.aeval (f a) (P i) / MvPolynomial.aeval (f a) (D i))
    (cover : ∀ᶠ a in 𝓝[≠] 0, ∃ i, MvPolynomial.aeval (f a) (D i) ≠ 0) :
    MeromorphicAt v 0 := by
  obtain ⟨i,hi⟩ := frequently_exists.mp cover.frequently
  have d := meromorphic_aeval h (D i)
  have ne := d.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun bad => by obtain ⟨_,hn,hz⟩ := (hi.and_eventually bad).exists; exact hn hz)
  apply ((meromorphic_aeval h (P i)).div d).congr
  filter_upwards [expr i,ne] with a e ha
  exact (e ha).symm

/-! ## Coverings -/

lemma high_basis : highIm.HasBasis (fun _ : ℝ => True) (fun b => {z | b < z.im}) :=
  atTop_basis_Ioi.comap Complex.im

/-- Every meromorphic-coordinate disk is tested (covering version). -/
lemma exists_test [TopologicalSpace T] [Fintype B]
    {S : Set (B → ℂ)} {p : T → S}
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (f : ℂ → B → ℂ) (h : ∀ i, MeromorphicAt (fun a => f a i) 0)
    (lands : ∀ᶠ a in 𝓝[≠] 0, f a ∈ S) :
    ∃ u : ℂ → T, Test (fun t => (p t).val) u ∧
      ∀ᶠ z in highIm, (p (u z)).val = f (diskParameter z) := by
  classical
  obtain ⟨b,_,hb⟩ := high_basis.eventually_iff.mp (tendsto_q.eventually
    (lands.and (meromorphic_vector f h).eventually_analyticAt))
  let U := {z : ℂ | b < z.im}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have large : U ∈ highIm := high_basis.mem_of_mem (show True from trivial)
  have cont : ContinuousOn (f ∘ diskParameter) U :=
    op.continuousOn_iff.mpr fun _ hz =>
      (hb hz).2.continuousAt.comp continuous_q.continuousAt
  let g : C(U,S) := ⟨fun z => ⟨f (diskParameter z.val),(hb z.property).1⟩,
    cont.domRestrict.subtype_mk _⟩
  have ne : U.Nonempty := nonempty_of_mem large
  have : ContractibleSpace U := (convex_halfSpace_im_gt b).contractibleSpace ne
  have := op.locallyPathConnectedSpace
  obtain ⟨z₀,h₀⟩ := ne
  obtain ⟨t₀,ht⟩ := onto (g ⟨z₀,h₀⟩)
  obtain ⟨G,⟨_,lift⟩,_⟩ := cover.existsUnique_continuousMap_lifts g _ _ ht
  let u z := if hz : z ∈ U then G ⟨z,hz⟩ else t₀
  have cu : ContinuousOn u U := by
    have : U.domRestrict u = G := funext fun z => dite_eq_left z.property
    rw [continuousOn_iff_continuous_domRestrict, this]
    exact G.continuous
  have e : ∀ᶠ z in highIm, (p (u z)).val = f (diskParameter z) := by
    filter_upwards [large] with z hz
    rw [show u z = _ from dite_eq_left hz]
    exact congrArg Subtype.val (congrFun lift ⟨z,hz⟩)
  exact ⟨u, ⟨mem_of_superset large (op.continuousOn_iff.mp cu), f,h,e⟩, e⟩

/-! ## Congruence -/

lemma LiftData.congr {X Y : ℂ → RSys ⊤ HT n} {W : Fil n} {t : GL n ℂ}
    (h : LiftData X W t) (e : X =ᶠ[highIm] Y) : LiftData Y W t where
  fiber := (h.fiber.and e).mono fun _ ⟨p,diskParameter⟩ => diskParameter ▸ p
  weight := (h.weight.and e).mono fun _ ⟨p,diskParameter⟩ => diskParameter ▸ p
  step := by
    filter_upwards [h.step,e,high_step.eventually e] with z p a b
    rwa [← a,← b]
  comparison := by
    filter_upwards [h.comparison,e,high_step.eventually e] with z p a b
    rwa [← a,← b]

end BoundaryDisk

open BoundaryDisk

lemma Monodromy.HasLimitHodgeFiltration.congr_f {N : Matrix n n ℂ} {W L : Fil n} {d : ℕ}
    {F G : ℂ → Fil n} (h : HasLimitHodgeFiltration N W F d L)
    (e : F =ᶠ[highIm] G) : HasLimitHodgeFiltration N W G d L := by
  obtain ⟨g,a,b,c,p⟩ := h
  exact ⟨g,a,b,c,(p.and e).mono fun _ ⟨pz,ez⟩ => ez ▸ pz⟩

lemma AdmissibleBoundary.congr_f {t : Matrix n n ℂ} {W : Fil n} {F G : ℂ → Fil n}
    (h : AdmissibleBoundary t W F) (e : F =ᶠ[highIm] G) : AdmissibleBoundary t W G where
  quasi := h.quasi
  nil := h.nil
  exp := h.exp
  boundary := h.boundary.imp fun _ ⟨r,p⟩ => ⟨r,fun d hd => (p d hd).congr_f e⟩

lemma BoundaryDisk.HasBoundaryData.congr {X Y : ℂ → RSys ⊤ HT n} (h : HasBoundaryData X) (e : X =ᶠ[highIm] Y) :
    HasBoundaryData Y := by
  obtain ⟨W,t,r,p⟩ := h
  exact ⟨W,t,r.congr e,p.congr_f (e.mono fun _ he => by simp only [he])⟩

/-! ## Polynomial coordinate changes -/

variable {T B C R : Type*} [TopologicalSpace T] [CommSemiring R] [Algebra R ℂ]

lemma BoundaryDisk.Test.poly {x : T → B → ℂ} {u : ℂ → T} (h : Test x u)
    (y : T → C → ℂ) (P : C → MvPolynomial B R)
    (e : ∀ t i, y t i = MvPolynomial.aeval (x t) (P i)) :
    Test y u := by
  obtain ⟨c,f,m,hf⟩ := h
  refine ⟨c,_,fun i => meromorphic_aeval m (P i),?_⟩
  filter_upwards [hf] with z hz
  exact funext fun i => (e _ i).trans (by rw [hz])

lemma AdmissibleOnDisks.of_poly {X : T → RSys ⊤ HT n}
    {x : T → B → ℂ} {y : T → C → ℂ} (h : AdmissibleOnDisks y X)
    (P : C → MvPolynomial B R)
    (e : ∀ t i, y t i = MvPolynomial.aeval (x t) (P i)) :
    AdmissibleOnDisks x X :=
  fun u hu => h u (hu.poly y P e)

end OAI.NumberTheory.Transcendence.IteratedPeriods
