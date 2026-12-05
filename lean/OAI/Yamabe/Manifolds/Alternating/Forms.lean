module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

namespace OAI

/-!
# Pointwise exterior operations: core definitions

All modules are over ℝ and normed. The type `Alternating E V n` of homogeneous degree n
forms is abbrev for Mathlib's ContinuousAlternatingMap, indexed by Fin n.
Use `Alternating.of0`, `Alternating.of1` to convert vectors or CLMs, with inverses `to0`, `to1`.
`GradedForm E V` is sequences thereof; this variant is convenient for algebra computations
(no cast headaches), or when one actually needs mixed forms.

`Alternating.wedge B α β` pairs V-valued and U-valued forms along a continuous bilinear map B.
There are also `pull` (precompose domain), `map` (postcompose), `contract` (ι, insert as first arg).

This definitions file avoids dependencies even in Manifolds; downstream APIs ideally import
only this much at their public boundary.
-/

public section

noncomputable section

namespace Yamabe.Manifolds

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

@[expose] section

abbrev Alternating (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] V

abbrev GradedForm (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ∀ n : ℕ, Alternating E V n

namespace Alternating

def equiv0 : V ≃ₗᵢ[ℝ] Alternating E V 0 :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V (Fin 0)

def of0 (v : V) : Alternating E V 0 := equiv0 v

def to0 (a : Alternating E V 0) : V := equiv0.symm a

def equiv1 : (E →L[ℝ] V) ≃ₗᵢ[ℝ] Alternating E V 1 :=
  ContinuousAlternatingMap.ofSubsingletonLIE 0

def of1 (f : E →L[ℝ] V) : Alternating E V 1 := equiv1 f

def to1 (a : Alternating E V 1) : E →L[ℝ] V := equiv1.symm a

def pullL (f : E →L[ℝ] F) : Alternating F V n →L[ℝ] Alternating E V n :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM f

def pull (f : E →L[ℝ] F) (a : Alternating F V n) : Alternating E V n :=
  a.compContinuousLinearMap f

def mapL : (U →L[ℝ] V) →L[ℝ] Alternating E U n →L[ℝ] Alternating E V n :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E U V (Fin n)

def map (f : U →L[ℝ] V) (a : Alternating E U n) : Alternating E V n :=
  f.compContinuousAlternatingMap a

def contractL : E →L[ℝ] Alternating E V (n+1) →L[ℝ] Alternating E V n :=
  ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap.flip

def contract (x : E) (a : Alternating E V (n+1)) : Alternating E V n :=
  a.curryLeft x

def castDegree (h : m = n) (a : Alternating E V m) : Alternating E V n := h ▸ a

/-- Include in mixed forms, as a homogeneous form. -/
def toGraded (a : Alternating E V n) : GradedForm E V := Pi.single n a

end Alternating

namespace GradedForm

def pull (f : E →L[ℝ] F) (a : GradedForm F V) : GradedForm E V := fun n => Alternating.pull f (a n)

def map (f : U →L[ℝ] V) (a : GradedForm E U) : GradedForm E V := fun n => Alternating.map f (a n)

def contract (x : E) (a : GradedForm E V) : GradedForm E V := fun n => Alternating.contract x (a (n+1))

def parity (a : GradedForm E V) : GradedForm E V := fun n => (-1 : ℝ)^n • a n

/-- Raw wedge evaluation, recursively via insertion at the first argument. -/
def wedgeRaw (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    (n : ℕ) → (Fin n → E) → W
| 0, _ => B (a 0 0) (b 0 0)
| n+1, v =>
  wedgeRaw B (contract (v 0) a) b n (fun i => v i.succ) +
  wedgeRaw B (parity a) (contract (v 0) b) n (fun i => v i.succ)

end GradedForm

end

namespace GradedForm

def wedge (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    GradedForm E W := fun n =>
  Classical.epsilon fun (w : Alternating E W n) => ∀ v, w v = wedgeRaw B a b n v

lemma _wedgeSpec (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V)
    (h : ∃ w : Alternating E W n, ∀ v, w v = wedgeRaw B a b n v) :
    ∀ v, wedge B a b n v = wedgeRaw B a b n v :=
  Classical.epsilon_spec h

end GradedForm

namespace Alternating

@[expose] def wedge (B : U →L[ℝ] V →L[ℝ] W) (a : Alternating E U m) (b : Alternating E V n) :
    Alternating E W (m+n) :=
  GradedForm.wedge B a.toGraded b.toGraded (m+n)

/-- Scalar wedge. -/
@[expose] def scalarWedge (a : Alternating E ℝ m) (b : Alternating E V n) : Alternating E V (m+n) :=
  wedge (ContinuousLinearMap.lsmul ℝ ℝ) a b

end Alternating

end Yamabe.Manifolds

end

end

end OAI
