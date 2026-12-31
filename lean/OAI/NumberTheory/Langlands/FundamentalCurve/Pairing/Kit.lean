module

public import OAI.NumberTheory.Langlands.Harmonic.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bunch
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Charts for the pairing construction

We work simultaneously for P2 unary and P3 powers. The `Kit` below just
bundles parameters; in the application it comes from a tower and level.
For a `Bunch` of legs it gives a chart and its evaluations on matched tuples.
Sections of various sheaves on powers will be described using raw data on the
chart (in particular elliptic points). `Shift` has the transport data needed
for substitutions including rows and mergers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory TimeGroup

/-- Parameters for local chart calculations. -/
structure Kit (k : Type) [Field k] where
  G : Ground
  g : Game G k
  arena : Arena G
  s : Scores arena g.R
  H : Harmonic G.K

variable {k : Type} [Field k] {n m : ℕ}

namespace Kit

variable (K : Kit k)

/-- Ordinary bunch abbreviation. -/
abbrev ord (n : ℕ) := Bunch.ordinary K.G.Z n

/-- Poses of the legs (cluster representatives on matched tuples). -/
abbrev Pose (n : ℕ) := Fin n → K.G.Z

variable (b : Bunch K.G.Z n)

/-- Ordinary chart, BEFORE cutting down to the tube. -/
abbrev A : CommAlgCat.{0} k := .of k (K.g.Chart b.c)

/-- Word ring. -/
abbrev word (I : Finset K.g.pool.I) : Subalgebra k (K.A b) :=
  (K.g.stage b.c).word I

/-- Pool ring. -/
abbrev R := K.g.R

/-- Reading at a matched tuple. -/
def eval (p : K.Pose n) : K.A b →ₐ[k] K.R := K.g.read (p ∘ b.idx)

theorem eval_eq (p : K.Pose n) :
    K.eval b p = K.g.read (p ∘ b.idx) := rfl

/-- Sum of weights, one per cluster. -/
def weight (p : K.Pose n) : ℝ := ∑ i, scale (p i)

lemma weight_pos [NeZero n] (p : K.Pose n) : 0 < K.weight p :=
  Finset.sum_pos (fun _ _ => scale_pos _) Finset.univ_nonempty

lemma le_weight (p : K.Pose n) (i) : scale (p i) ≤ K.weight p :=
  Finset.single_le_sum (f := fun j => scale (p j))
    (fun _ _ => (scale_pos _).le) (Finset.mem_univ i)

@[simp] lemma weight_one : K.weight (1 : K.Pose n) = n := by simp [weight]

@[simp] lemma weight_unary (p : K.Pose 1) : K.weight p = scale (p 0) := by simp [weight]

end Kit

/-- A leg substitution, possibly also changing level. -/
structure Route (K L : Kit k) (n m : ℕ) where
  proj : L.G.Z →* K.G.Z
  proj_scale (z) : scale (proj z) = scale z
  leg : Fin n → Fin m
  z : Fin n → K.G.Z
  includeH : K.H →ₗᵢ[ℂ] L.H

variable {K L : Kit k} {b : Bunch K.G.Z n} {c : Bunch L.G.Z m}

namespace Route

variable (r : Route K L n m)

/-- Induced tuple (contravariant). -/
def act (p : L.Pose m) : K.Pose n := fun i => r.z i * r.proj (p (r.leg i))

theorem act_apply (p : L.Pose m) (i) :
    r.act p i = r.z i * r.proj (p (r.leg i)) := rfl

@[simp] theorem act_one : r.act 1 = r.z := funext fun _ => by simp [act]

theorem weight_le (p : L.Pose m) :
    K.weight (r.act p) ≤ K.weight r.z * L.weight p := by
  unfold Kit.weight
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [act_apply, scale_mul, proj_scale]
  exact mul_le_mul_of_nonneg_left (L.le_weight _ _) (scale_pos _).le

end Route

/-- Chart and wire data of a substitution on matched tuples. -/
structure Shift (K L : Kit k) (b : Bunch K.G.Z n) (c : Bunch L.G.Z m)
    extends Route K L n m where
  f : K.A b ⟶ L.A c
  word (I) : ∃ J, ∀ a ∈ K.word b I, f a ∈ L.word c J
  wire : K.R →ₐ[k] L.R
  eval (p a) : L.eval c p (f a) = wire (K.eval b (toRoute.act p) a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
