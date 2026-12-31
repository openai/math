module

public import OAI.NumberTheory.Langlands.RS.Fiber
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Equivariant families on adelic GL
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open Function Filter

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

/-- Local data at all places, with no compatibility asserted. -/
abbrev Family := ∀ v : Place F, Fiber (MGL n v.Comp)

variable {n F} (A : Family n F)

/-- Tuple of local vectors. -/
abbrev Family.Vec := ∀ v, (A v).V

/-- Action on tuples. -/
def Family.act (g : MGL n (Adele F)) (x : A.Vec) : A.Vec :=
  fun v => (A v).act (MGL.eval v g) (x v)

/-- A multilinear equivariant map from local vectors to functions on adelic GL.
Typically extended by zero outside the restricted product. -/
structure Realization where
  toFun : A.Vec → MGL n (Adele F) → ℂ
  equivariant (x) (g h) : toFun x (g * h) = toFun (A.act h x) g
  add [DecidableEq (Place F)] (x) (v) (y z) (g) :
    toFun (update x v (y + z)) g = toFun (update x v y) g + toFun (update x v z) g
  smul [DecidableEq (Place F)] (x) (v) (c : ℂ) (y) (g) :
    toFun (update x v (c • y)) g = c • toFun (update x v y) g
  continuous_update [DecidableEq (Place F)] (x) (v) :
    Continuous (fun p : (A v).V × MGL n (Adele F) => toFun (update x v p.1) p.2)

namespace Realization

variable {A}

instance : CoeFun (Realization A) (fun _ => A.Vec → MGL n (Adele F) → ℂ) :=
  ⟨toFun⟩

variable (φ : Realization A)

theorem continuous (x) : Continuous (φ x) := by
  classical
  let v : Place F := Classical.ofNonempty
  have h := (φ.continuous_update x v).comp
    (continuous_const (y := x v) |>.prodMk (continuous_id' (X := MGL n (Adele F))))
  simpa only [comp_def, update_eq_self] using h

/-- The realization is supported in tuples agreeing almost everywhere with
the given tuple of vacuum vectors. -/
def Restricted (vac : A.Vec) : Prop :=
  ∀ x g, φ x g ≠ 0 → ∀ᶠ v in cofinite, x v = vac v

end Realization
end OAI.NumberTheory.Langlands.RS
