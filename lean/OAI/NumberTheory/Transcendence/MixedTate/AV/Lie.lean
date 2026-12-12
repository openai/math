module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lie algebra and exponential: definitions

We use the relative tangent space at zero. On complex points we characterize
the exponential by its derivative at zero along each line. We will prove
existence, uniqueness, and uniformization results in the smooth case.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H : AGp S}

section Algebraic
variable {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R}

/-- Lie algebra: tangent space at the identity, over a local-ring-valued point
of the base. -/
@[ext]
structure Lie (G : AGp S) (s : S.pt R) where
  tan : G.alg.π.Tangent (0 : G.pt s).val

namespace Lie

def equiv (G : AGp S) (s : S.pt R) :
    G.Lie s ≃ G.alg.π.Tangent (0 : G.pt s).val where
  toFun := tan
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (G.Lie s) := (equiv G s).addCommGroup

def addEquiv (G : AGp S) (s : S.pt R) :
    G.Lie s ≃+ G.alg.π.Tangent (0 : G.pt s).val :=
  { equiv G s with map_add' := fun _ _ => rfl }

instance : Module R (G.Lie s) := (addEquiv G s).module R

def tanEquiv (G : AGp S) (s : S.pt R) :
    G.Lie s ≃ₗ[R] G.alg.π.Tangent (0 : G.pt s).val :=
  (addEquiv G s).linearEquiv R

variable (v w : G.Lie s) (a : R)

@[simp] lemma tanEquiv_apply : tanEquiv G s v = v.tan := rfl
@[simp] lemma tan_symm_tanEquiv (t) : ((tanEquiv G s).symm t).tan = t := rfl

@[simp] lemma tan_zero : (0 : G.Lie s).tan = 0 := rfl
@[simp] lemma tan_add : (v + w).tan = v.tan + w.tan := rfl
@[simp] lemma tan_neg : (-v).tan = -v.tan := rfl
@[simp] lemma tan_sub : (v - w).tan = v.tan - w.tan := rfl
@[simp] lemma tan_smul : (a • v).tan = a • v.tan := rfl

lemma ext_regAt {v w : G.Lie s}
    (h : ∀ f, G.alg.X.RegAt (0 : G.pt s).val.support f → v.tan.raw f = w.tan.raw f) :
    v = w :=
  Lie.ext (Scheme.Hom.Tangent.ext_regAt h)

/-- Evaluate on a raw function. -/
def eval (G : AGp S) (s : S.pt R) (f : G.alg.X.Raw) : G.Lie s →ₗ[R] R where
  toFun v := v.tan.raw f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (f : G.alg.X.Raw) : eval G s f v = v.tan.raw f := rfl

end Lie

abbrev ratLie (G : AGp (Sp R)) := G.Lie (Sp.pt (.id R))

/-- Dimension, measured by the Lie algebra. -/
def dim {k : Type} [Field k] (G : AGp (Sp k)) : ℕ := Module.finrank k G.ratLie

end Algebraic

section Complex

variable {s : S.pt ℂ}

instance : Module ℝ (G.Lie s) := Module.compHom _ (algebraMap ℝ ℂ)

instance : IsScalarTower ℝ ℂ (G.Lie s) where
  smul_assoc x y v := by rw [Algebra.smul_def, mul_smul]; rfl

instance : TopologicalSpace (G.pt s) := .induced pt.val inferInstance

lemma isEmbedding_val : Topology.IsEmbedding (pt.val : G.pt s → _) :=
  ⟨⟨rfl⟩, fun _ _ h => pt.ext h⟩

@[fun_prop] lemma continuous_val : Continuous (pt.val : G.pt s → _) :=
  isEmbedding_val.continuous

def rawHomeo (G : AGp S) (s : S.pt ℂ) : G.pt s ≃ₜ G.alg.pt s where
  toEquiv := G.rawEquiv s
  continuous_toFun := continuous_induced_rng.mpr continuous_val
  continuous_invFun := isEmbedding_val.continuous_iff.mpr continuous_subtype_val

@[simp] lemma rawHomeo_toEquiv : (G.rawHomeo s).toEquiv = G.rawEquiv s := rfl
@[simp] lemma rawHomeo_apply (x : G.pt s) : G.rawHomeo s x = G.rawEquiv s x := rfl
@[simp] lemma symm_rawHomeo_apply (x : G.alg.pt s) :
    (G.rawHomeo s).symm x = (G.rawEquiv s).symm x := rfl

/-- An analytic one-parameter subgroup, characterized at zero. -/
structure IsLine (f : ℂ →+ G.pt s) (v : G.Lie s) : Prop where
  cont : ContinuousAt (f : ℂ → G.pt s) 0
  deriv (a : G.alg.X.Raw) (ha : G.alg.X.RegAt (0 : G.pt s).val.support a) :
    HasDerivAt (fun z => (f z).val.eval a) (v.tan.raw a) 0

/-- A characterization of the exponential. -/
def IsExp (e : G.Lie s →+ G.pt s) : Prop :=
  ∀ v : G.Lie s, IsLine (e.comp (.mk' (fun z => z • v) (fun _ _ => add_smul _ _ _))) v

open Classical in
/-- The exponential (fallback 0 should existence fail). -/
@[irreducible]
def exp (G : AGp S) (s : S.pt ℂ) : G.Lie s →+ G.pt s :=
  if h : ∃ e : G.Lie s →+ G.pt s, IsExp e then h.choose else 0

lemma isExp_exp (h : ∃ e : G.Lie s →+ G.pt s, IsExp e) : IsExp (G.exp s) := by
  unfold exp
  rw [dite_eq_left h]
  exact h.choose_spec

/-- Integral periods. -/
def lattice (G : AGp S) (s : S.pt ℂ) : Submodule ℤ (G.Lie s) :=
  LinearMap.ker (G.exp s).toIntLinearMap

lemma mem_lattice {v : G.Lie s} : v ∈ G.lattice s ↔ G.exp s v = 0 := Iff.rfl

@[simp] lemma exp_lattice (v : G.lattice s) : G.exp s v = 0 := v.property

end Complex

end OAI.NumberTheory.Transcendence.AGp
