module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectionGenerators
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Itineraries giving a full-rank shear (*Arithmetic estimates* H/K)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Set Filter _root_.Topology Matrix

inductive Stop (Z : Type)
  | start
  | aux
  | mid (z : Z)

def Stop.read {Z R : Type} (f : Z → R) (a b : R) : Stop Z → R
  | .start => a
  | .aux => b
  | .mid z => f z

/-- One line of itinerary for an index in the matrix. -/
structure Stem (Z : Type) where
  n : ℕ
  stop : Fin (n+1) → Stop Z
  start : stop 0 = .start
  last : stop (Fin.last n) = .aux

namespace Stem

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
variable {Z : Type} (s : Stem Z)

lemma pos : 0 < s.n := by
  by_contra h
  have e : (0 : Fin (s.n+1)) = Fin.last _ := Fin.ext (by simp; omega)
  have t := s.start
  rw [e,s.last] at t
  cases t

/-- Selected itineraries have several steps, with all intermediate vertices mid.
Not needed for the formalism in general. -/
structure Clean : Prop where
  long : 2 ≤ s.n
  inside (i) : i ≠ 0 → i ≠ Fin.last s.n → ∃ z, s.stop i = .mid z

structure Run (f : Z → ℂ) (x : P.Y) where
  node : Fin (s.n+1) → P.Y
  source : node 0 = x
  over (i) : P.base (node i) = P.base x
  coord (i) : P.z (node i) = Stop.read f (P.z x) (P.aux (P.base x)) (s.stop i)

namespace Run
variable {s} {f : Z → ℂ} {x : P.Y}

def target (r : s.Run f x) := r.node (Fin.last s.n)

lemma lands (r : s.Run f x) : r.target ∈ P.landing := by
  change P.z (r.node _) = _
  unfold target; rw [r.coord, s.last, r.over]
  rfl

def By (r : s.Run f x) (R : P.Y → P.Y → Prop) : Prop :=
  ∀ i : Fin s.n, R (r.node i.castSucc) (r.node i.succ)

def Short (r : s.Run f x) : Prop := r.By (Stride P.co)

end Run

end Stem

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {I : Type} [Fintype I] [DecidableEq I]

/-- A full-rank itinerary. -/
structure ShearRoutes (B : Bell P I) (Z : Type) where
  line : I → Stem Z
  name : I → B.Name
  mat : Matrix I I ℤ
  det : mat.det ≠ 0

namespace ShearRoutes
variable {B : Bell P I} {Z : Type} {f : Z → ℂ} {x : P.Y}

def Clean (c : ShearRoutes B Z) : Prop :=
  ∀ i, (c.line i).Clean

def By (c : ShearRoutes B Z) (R : P.Y → P.Y → Prop) (f : Z → ℂ) (x : P.Y) : Prop :=
  ∀ i, ∃ r : (c.line i).Run f x, r.By R ∧ B.note (c.name i) r.target = c.mat.col i

def Sings (c : ShearRoutes B Z) (f : Z → ℂ) (x : P.Y) : Prop :=
  c.By (Stride P.co) f x

-- Generation: ChordProof.

end ShearRoutes

/-- Generating paths at an arc or other mark. -/
structure PathDesign (B : Bell P I) (x : P.Y) where
  tip (i : I) : P.Y
  lands (i : I) : tip i ∈ P.landing
  path (i : I) : Path x (tip i)
  inside (i : I) (s) : P.base (path i s) = P.base x
  name (i : I) : B.Name
  mat : Matrix I I ℤ
  sample (i : I) : B.note (name i) (tip i) = mat.col i
  det : mat.det ≠ 0

namespace ShearRoutes

variable {B : Bell P I} {Z : Type} {f : Z → ℂ} {x : P.Y}

def Follows (c : ShearRoutes B Z) (f : Z → ℂ) (d : PathDesign B x) (ε : ℝ) : Prop :=
  c.Clean ∧ c.mat = d.mat ∧ c.name = d.name ∧
    ∀ i, ∃ r : (c.line i).Run f x, r.target = d.tip i ∧ r.Short ∧
      PathMesh (fun s => P.z (d.path i s)) ε (fun k => P.z (r.node k))

theorem Follows.sings {c : ShearRoutes B Z} {d : PathDesign B x} {ε} (h : c.Follows f d ε) :
    c.Sings f x := by
  intro i
  replace h := h.2
  obtain ⟨r,t,s,_⟩ := h.2.2 i
  exact ⟨r,s,by rw [t,h.1,h.2.1,d.sample]⟩

end ShearRoutes

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
