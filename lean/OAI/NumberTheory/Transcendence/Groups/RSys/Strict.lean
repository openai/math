module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.GLDiagram
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! # Strictness for systems with all slots present

Some classes of comparison systems have all slots present: every collection
of operators on their rational spaces (over ℂ) respecting the rational
linear and bilinear intertwiners of slots and slot-triviality, already comes
from a single slot.

* `StrictSlots`: such a class of systems. This notion ignores the periods.
* `StrictSlots.generate`: preserved under generation.
* See `StrictCompact` for consequences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

open Matrix
open scoped Kronecker

variable {K L : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (p : Pred K I)

/-- Object belonging to predicate. -/
structure Obj where
  {idx : Type}
  [dec : DecidableEq idx]
  [fin : Fintype idx]
  sys : RSys K I idx
  prop : p sys

attribute [instance] Obj.dec Obj.fin

local notation "σ" => algebraMap ℚ ℂ

/-- All rational relations of our kinds respected by the slots, made
into a diagram. -/
def slotDiagram : GLDiagram (fun v : p.Obj ↦ v.idx) ℚ where
  fixed v := ∀ i, v.sys.T i = 1
  arr v w f := ∀ i,
    (w.sys.T i).val * f.map σ = f.map σ * (v.sys.T i).val
  pair v w u f := ∀ i,
    (u.sys.T i).val * f.map σ = f.map σ * ((v.sys.T i).val ⊗ₖ (w.sys.T i).val)
  identity v i := by simp

theorem slotDiagram_holds (i : I) :
    p.slotDiagram.Holds σ (fun v ↦ v.sys.T i) where
  fixed h := h i
  arr h := h i
  pair h := h i

/-- The slots account for all the solutions of `slotDiagram`. -/
def StrictSlots : Prop :=
  ∀ g, p.slotDiagram.Holds σ g → ∃ i, ∀ v, g v = v.sys.T i

variable {p}

namespace StrictSlots

variable {q : Pred L I}

/-- Transfer to another predicate with the same slots.
Systems agree up to comparisons, which play no role. -/
theorem transfer (h : p.StrictSlots)
    (forward : ∀ v : p.Obj, ∃ Y, q Y ∧ Y.T = v.sys.T)
    (back : ∀ v : q.Obj, ∃ X, p X ∧ X.T = v.sys.T) :
    q.StrictSlots := by
  choose y hy he using forward
  let f (v : p.Obj) : q.Obj := ⟨y v, hy v⟩
  have hf (v : p.Obj) : (f v).sys.T = v.sys.T := he v
  intro g hg
  have h' : p.slotDiagram.Holds σ (fun v ↦ g (f v)) := by
    constructor
    · exact fun {v} hv ↦ hg.fixed (fun j ↦ by rw [hf]; exact hv j)
    · exact fun {v w a} ha ↦ hg.arr (v := f v) (w := f w) (f := a)
        (fun j ↦ by rw [hf, hf]; exact ha j)
    · exact fun {v w u a} ha ↦ hg.pair (v := f v) (w := f w) (u := f u) (f := a)
        (fun j ↦ by rw [hf, hf, hf]; exact ha j)
  obtain ⟨i, hi⟩ := h _ h'
  refine ⟨i, fun v ↦ ?_⟩
  obtain ⟨X, hX, e⟩ := back v
  let w : p.Obj := ⟨X, hX⟩
  have e' : (f w).sys.T = v.sys.T := (hf w).trans e
  have a := hg.arr (v := f w) (w := v) (f := 1) (fun j ↦ by rw [e']; simp)
  have hx : g v = g (f w) := Units.ext (by simpa using a)
  exact hx.trans ((hi w).trans (congrFun e i))

end StrictSlots

/-- A compatible operator family. -/
def Operator (p : Pred K I) :=
  { g // p.slotDiagram.Holds σ g }

namespace Operator

variable {X : RSys K I n} {Y : RSys K I m}
variable (g : p.Operator)

/-- Component on an object. -/
def atSys (hX : p X) : GL n ℂ := g.val ⟨X, hX⟩

theorem comm (hX : p X) (hY : p Y) (f : Matrix m n ℚ)
    (h : ∀ i, (Y.T i).val * f.map σ = f.map σ * (X.T i).val) :
    (g.atSys hY).val * f.map σ = f.map σ * (g.atSys hX).val :=
  g.prop.arr (v := ⟨X, hX⟩) (w := ⟨Y, hY⟩) (f := f) h

theorem isHom (hX : p X) (hY : p Y) {f : Matrix m n ℂ}
    (h : X.IsHom Y f) :
    f * (g.atSys hX).val = (g.atSys hY).val * f := by
  obtain ⟨f, rfl⟩ := isRationalPoint_matrix_iff_range.mp h.rat
  exact (g.comm hX hY f (fun i ↦ (h.comm i).symm)).symm

theorem pair {k : Type} [DecidableEq k] [Fintype k] {Z : RSys K I k}
    (hX : p X) (hY : p Y) (hZ : p Z) (f : Matrix k (n × m) ℚ)
    (h : ∀ i, (Z.T i).val * f.map σ = f.map σ * ((X.T i).val ⊗ₖ (Y.T i).val)) :
    (g.atSys hZ).val * f.map σ = f.map σ * ((g.atSys hX).val ⊗ₖ (g.atSys hY).val) :=
  g.prop.pair (v := ⟨X, hX⟩) (w := ⟨Y, hY⟩) (u := ⟨Z, hZ⟩) (f := f) h

theorem id_of_trivial (hX : p X) (h : ∀ i, X.T i = 1) :
    g.atSys hX = 1 :=
  g.prop.fixed h

theorem unit (hu : p (unit K I)) :
    g.atSys hu = 1 :=
  g.id_of_trivial hu (fun _ ↦ rfl)

theorem sum (hX : p X) (hY : p Y) (hs : p (X.sum Y)) :
    g.atSys hs = glSum (g.atSys hX, g.atSys hY) := by
  have h₁ := g.comm hX hs (fromRows 1 0)
    (by intro; simp [fromRows_map, fromBlocks_mul_fromRows, fromRows_mul])
  have h₂ := g.comm hY hs (fromRows 0 1)
    (by intro; simp [fromRows_map, fromBlocks_mul_fromRows, fromRows_mul])
  simp [fromRows_map, fromRows_mul] at h₁ h₂
  apply Units.ext
  have he : (1 : Matrix (n ⊕ m) (n ⊕ m) ℂ) =
      fromCols (fromRows 1 0) (fromRows 0 1) := by
    ext (_ | _) (_ | _) <;> simp [Matrix.one_apply]
  rw [← Matrix.mul_one (g.atSys hs).val, he, mul_fromCols, h₁, h₂, glSum_val]
  ext (_ | _) (_ | _) <;> rfl

theorem tens (hX : p X) (hY : p Y) (ht : p (X.tens Y)) :
    g.atSys ht = glTens (g.atSys hX, g.atSys hY) := by
  have h := g.pair hX hY ht 1 (by intro; simp)
  exact Units.ext (by simpa using h)

theorem dual (hX : p X) (hd : p X.dual) (hu : p (RSys.unit K I)) :
    g.atSys hd = glDual (g.atSys hX) := by
  let f : Matrix Unit (n × n) ℚ := .of fun _ i ↦ if i.1 = i.2 then 1 else 0
  have aux (A B : Matrix n n ℂ) :
      f.map σ = f.map σ * (A ⊗ₖ B) ↔ Aᵀ * B = 1 := by
    rw [eq_comm, ← Matrix.ext_iff, ← Matrix.ext_iff]
    simp [Matrix.mul_apply, f, Fintype.sum_prod_type, ite_mul,
      kroneckerMap_apply, Matrix.one_apply]
  have h := g.pair hd hX hu f (by intro; simp [aux])
  rw [g.unit, Units.val_one, Matrix.one_mul, aux] at h
  have e : (g.atSys hd).valᵀ = (g.atSys hX)⁻¹.val := by
    rw [← Matrix.one_mul ((g.atSys hX)⁻¹.val), ← h, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  exact Units.ext (by rw [glDual_val, ← e, transpose_transpose])

theorem descends (hp : p.TensorClosed)
    (hY : p Y) (h : X.Subquotient Y)
    {i : I} (hi : g.atSys hY = Y.T i) :
    g.atSys (hp.subquotient hY h) = X.T i := by
  have hX := hp.subquotient hY h
  obtain ⟨u, Z, a, b, ha, ia, hb, sb⟩ := h
  have hZ : p Z := by
    refine hp.subquotient hY ⟨u, Z, a, 1, ha, ia, ?_, ?_⟩
    · refine ⟨isRationalPoint_one, ?_, fun _ ↦ by simp⟩
      simp [dR]
    · exact fun v ↦ ⟨v, one_mulVec v⟩
  have hi' : g.atSys hZ = Z.T i := by
    obtain ⟨c, -, hc⟩ := ha.rat.exists_leftInverse ia
    have e : a * (g.atSys hZ).val = a * (Z.T i).val := by
      rw [g.isHom hZ hY ha, hi, ha.comm]
    exact Units.ext (by simpa [← Matrix.mul_assoc, hc] using congrArg (c * ·) e)
  obtain ⟨c, hc⟩ := mulVec_surjective_iff_exists_right_inverse.mp sb
  have e : (g.atSys hX).val * b = (X.T i).val * b := by
    rw [← g.isHom hZ hX hb, hi', hb.comm]
  exact Units.ext (by simpa [Matrix.mul_assoc, hc] using congrArg (· * c) e)

end Operator

/-- Closure under tensor operations and subquotients preserves strictness. -/
theorem StrictSlots.generate (h : p.StrictSlots) : p.Generate.StrictSlots := by
  intro G hG
  let f (v : p.Obj) : p.Generate.Obj := ⟨v.sys, .of v.prop⟩
  obtain ⟨i, hi⟩ := h _ (hG.reindex f)
  refine ⟨i, ?_⟩
  let g : p.Generate.Operator := ⟨G, hG⟩
  rintro ⟨X, hX⟩
  change g.atSys hX = X.T i
  induction hX with
  | of hX => exact hi ⟨_, hX⟩
  | unit => exact g.unit .unit
  | sum hX hY ih jh => rw [g.sum hX hY, ih, jh]; rfl
  | tens hX hY ih jh => rw [g.tens hX hY, ih, jh]; rfl
  | dual hX ih => rw [g.dual hX _ .unit, ih]; rfl
  | subquotient hY hs ih => exact g.descends p.tensorClosed_generate hY hs ih

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
