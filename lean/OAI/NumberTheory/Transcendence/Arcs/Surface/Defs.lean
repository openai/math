module

public import OAI.NumberTheory.Transcendence.Curves.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Topology Filter Set MeasureTheory
open Curves (πpath)
open scoped unitInterval

/-- Topological surface with finitely many marks of indicated branch orders.
Manifold assumption omitted (follows from existence of a raw point). -/
structure Profile where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [pc : PathConnectedSpace X]
  [lpc : LocallyPathConnectedSpace X]
  [t2 : T2Space X]
  [sc : SecondCountableTopology X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  marks : Set X
  finite : marks.Finite
  nonempty : marks.Nonempty
  k : X → ℕ
  k_pos (x) : 0 < k x
  k_one {x} (hx : x ∉ marks) : k x = 1

attribute [instance] Profile.top Profile.compact Profile.pc Profile.lpc Profile.t2 Profile.sc
  Profile.meas Profile.borel

/-- Additive function on homotopy classes of paths. -/
structure Cocycle (X : Type*) [TopologicalSpace X] (A : Type*) [AddCommGroup A] where
  ev {x y : X} : πpath x y → A
  trans {x y z : X} (p : πpath x y) (q : πpath y z) : ev (p.trans q) = ev p + ev q

/-- Relative cohomology: additive function on path classes between marks. -/
structure Period (B : Profile) (A : Type*) [AddCommGroup A] where
  ev {x y : B.X} (hx : x ∈ B.marks) (hy : y ∈ B.marks) : πpath x y → A
  trans {x y z : B.X} (hx : x ∈ B.marks) (hy : y ∈ B.marks) (hz : z ∈ B.marks)
    (p : πpath x y) (q : πpath y z) :
    ev hx hz (p.trans q) = ev hx hy p + ev hy hz q

/-- Restrict a cocycle to paths with endpoints in the marks. -/
def Cocycle.period {B : Profile} {A : Type*} [AddCommGroup A]
    (c : Cocycle B.X A) : Period B A where
  ev _ _ p := c.ev p
  trans _ _ _ p q := c.trans p q

/-- No continuity on primitives assumed. -/
def Primitive {X A : Type*} [TopologicalSpace X] [AddCommGroup A]
    (c : Cocycle X A) (U : Set X) (f : X → A) : Prop :=
  ∀ ⦃x y : X⦄ (p : Path x y), range p ⊆ U → c.ev (.mk p) = f y - f x

/-- Local uniformizer, centered at x. -/
structure Centered (B : Profile) (c : Cocycle B.X ℂ) (x : B.X)
    (e : OpenPartialHomeomorph B.X ℂ) : Prop where
  mem : x ∈ e.source
  zero : e x = 0
  prim : Primitive c e.source (fun y => e y ^ B.k x)

/-- Local power-map model. Precisely: c encodes a Riemann surface structure and
nonzero holomorphic differential with the indicated multiplicities, by recording
its integrals on paths. -/
def IsForm (B : Profile) (c : Cocycle B.X ℂ) : Prop :=
  ∀ x, ∃ e, Centered B c x e

structure Raw (B : Profile) where
  c : Cocycle B.X ℂ
  isForm : IsForm B c

namespace Raw

variable {B : Profile} (α : Raw B) {x y : B.X}

/-- Relative periods. -/
def period : Period B ℂ := α.c.period

/-- Development of a path, starting from zero. -/
def dev (p : Path x y) (t : I) : ℂ := α.c.ev (.mk (p.subpath 0 t))

def Straight (p : Path x y) : Prop :=
  ∀ t : I, α.dev p t = (t : ℝ) • α.c.ev (.mk p)

/-- Oriented saddle connection. -/
structure Saddle (p : Path x y) : Prop where
  source : x ∈ B.marks
  target : y ∈ B.marks
  internal : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks
  straight : α.Straight p
  ne : α.c.ev (.mk p) ≠ 0

/-- Lip cost bound with real parameter. -/
def Cost (p : Path x y) (a : ℝ) : Prop :=
  ∀ t u, dist (α.dev p t) (α.dev p u) ≤ a * dist t u

/-- Flat length to realize a path class. -/
def length (p : πpath x y) : ℝ :=
  sInf {a | ∃ q : Path x y, Path.Homotopic.Quotient.mk q = p ∧ α.Cost q a}

def d (x y : B.X) : ℝ :=
  ⨅ p : πpath x y, α.length p

/-- Saddle systole. -/
def sys : ℝ :=
  sInf {r | ∃ (x y : B.X) (p : Path x y), α.Saddle p ∧ ‖α.c.ev (.mk p)‖ = r}

/-- Lipschitz cocycle relative to α. -/
def Lip {A : Type*} [SeminormedAddCommGroup A] (f : Cocycle B.X A) (a : ℝ) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y), ‖f.ev p‖ ≤ a * α.length p

/-- Closeness for a fixed topological marking. β-primitive displacements minus
α-primitive displacements have small Lipschitz cost wrt α geometry. -/
def Close (β : Raw B) (a : ℝ) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y), ‖β.c.ev p - α.c.ev p‖ ≤ a * α.length p

/-- Flat area: Euclidean in translation coordinates, zero on marks. -/
structure AreaMeasure (μ : Measure B.X) : Prop where
  finite : IsFiniteMeasure μ
  marks : μ B.marks = 0
  chart (e : OpenPartialHomeomorph B.X ℂ) (hs : e.source ⊆ B.marksᶜ)
    (he : Primitive α.c e.source e) {s : Set B.X} (h : s ⊆ e.source) :
    μ s = volume (e '' s)

def vol : Measure B.X := Classical.epsilon α.AreaMeasure

def area : ℝ := α.vol.real univ

end Raw

def remark (B : Profile) : Subgroup (B.X ≃ₜ B.X) where
  carrier := {e | ∀ x, (e x ∈ B.marks ↔ x ∈ B.marks) ∧ B.k (e x) = B.k x}
  one_mem' _ := ⟨.rfl, rfl⟩
  mul_mem' he hf x := ⟨(he _).1.trans (hf x).1, (he _).2.trans (hf x).2⟩
  inv_mem' {e} he x := by
    obtain ⟨h₁, h₂⟩ := he (e.symm x)
    rw [e.apply_symm_apply] at h₁ h₂
    exact ⟨h₁.symm, h₂.symm⟩

/-- Profile-preserving re-markings (not required to preserve labels). -/
def Remark (B : Profile) := ↥(remark B)

namespace Remark

variable {B : Profile} (e : Remark B) {x y : B.X}

instance : Group (Remark B) := inferInstanceAs (Group ↥(remark B))

def homeo : B.X ≃ₜ B.X := e.1

instance : CoeFun (Remark B) (fun _ => B.X → B.X) := ⟨fun e => e.homeo⟩

def cm : C(B.X, B.X) := ⟨e, e.homeo.continuous⟩

def path (p : πpath x y) : πpath (e x) (e y) := p.map e.cm

lemma marks (hx : x ∈ B.marks) : e x ∈ B.marks := (e.2 x).1.mpr hx

/-- e pushes α to β. -/
def Sends (α β : Raw B) : Prop :=
  ∀ ⦃x y⦄ (p : πpath x y), β.c.ev (e.path p) = α.c.ev p

/-- Trivial action on relative cohomology. -/
def Neutral : Prop :=
  ∀ (v : Period B ℂ) ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
    v.ev (e.marks hx) (e.marks hy) (e.path p) = v.ev hx hy p

end Remark

end OAI.NumberTheory.Transcendence.Arcs.Surface
