module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Twists
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Sheets
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Modes

/-!
# Steps between waypoints

A step gives an exact matrix at each inner index. Its endpoints correspond to
sites in the iterated limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Matrix Holonomy
open scoped Kronecker

/-! Scoped instances for the finite path index sets. -/

namespace Speed

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a : ℕ}

@[reducible] scoped instance : Fintype (ComplexDigits a (Ix d ι)) := inferInstance
@[reducible] scoped instance : DecidableEq (ComplexDigits a (Ix d ι)) := inferInstance

end Speed

open Speed

/-- A leg between waypoints. -/
inductive Leg (N : Type) (d : ℕ) (ι : Type) where
| travel (x y : N) (j : ι)
| pull (x : N) (u v : Ix d ι → ℤ)
| reflect (x : N)

variable {N : Type} {d : ℕ} {P : Pole} {ι : Type}

def Leg.src : Leg N d ι → N
| travel x .. | pull x .. | reflect x => x

def Leg.dst : Leg N d ι → N
| travel _ y .. | pull y .. | reflect y => y

section
variable [Fintype ι] [DecidableEq ι]

/-- The ideal permutation. -/
def Leg.ideal (a : ℕ) (L : Type) : Leg N d ι → Equiv.Perm (RegisterPair a L (Ix d ι))
| travel .. => 1
| pull _ u v => cable a L u v
| reflect .. => mirror a L (Ix d ι)

/-- Exact analytic matrix, given endpoints. -/
noncomputable def Leg.trueMat (s : N → Holonomy.Site P ι) (a : ℕ) (L : Type)
    [Fintype L] [DecidableEq L] (D : ℕ) : Leg N d ι →
    Matrix (Fin D × RegisterPair a L (Ix d ι)) (Fin D × RegisterPair a L (Ix d ι)) ℂ
| travel x y j => Meromorphic.exactTransport (mark d a L j (s x (j,true))) (mark d a L j (s y (j,true))) D
| pull _ u v => 1 ⊗ₖ (cable a L u v).pmat ℂ
| reflect .. => 1 ⊗ₖ (mirror a L (Ix d ι)).pmat ℂ

end

/-- Differ at most on target slot j. -/
def Replace (j : ι) (x y : Holonomy.Site P ι) : Prop :=
  ∀ k, k ≠ (j,true) → x k = y k

/-- Column compares to the unit. -/
def Green [Fintype ι] [DecidableEq ι] (v : Ix d ι → ℤ) (x : Holonomy.Site P ι) : Prop :=
  (cmp d x).val *ᵥ (fun j => (v j : ℂ)) = Pi.single emptyIx 1

open Calibration Filter Topology

variable {p : Plan}

/-- Waypoint interpretation. -/
structure Node (f : SelectedScales p) (P : Pole) (ι : Type) where
  ref : Holonomy.Site P ι
  site : f.I → Holonomy.Site P ι
  actual : f.I → ℕ → Holonomy.Site P ι
  tendsto : Tendsto site f.V (𝓝 ref)
  inner : ∀ᶠ i in f.V, Tendsto (actual i) cloud (𝓝 (site i))

variable [Fintype ι] [DecidableEq ι] {f : SelectedScales p}

/-- Leg suitable for the three geometry estimates, given node interpretation. -/
def Leg.Allowed (r : N → Node f P ι) : Leg N d ι → Prop
| travel x y j => ∀ᶠ i in f.V, Replace j ((r x).site i) ((r y).site i)
| pull x _ v => ∀ᶠ i in f.V, Green v ((r x).site i)
| reflect .. => True

variable (d ι)

/-- Label pair rack. -/
abbrev duoRack (B) := (pathRack d ι B).prod (pathRack d ι B)

/-- Pair with mode. -/
abbrev wireRack (B D) := (modeRack D).prod (duoRack d ι B)

/-- Pair with doubled mode. -/
abbrev doubleRack (B D) := (mode2Rack D).prod (duoRack d ι B)

variable {d ι}

/-- Exact analytic matrix at one leg and sample. -/
noncomputable def Leg.matrix (B D) (r : N → Node f P ι) (i : f.I) (e : Leg N d ι) :
    Presentation.Mats (wireRack d ι B D (f.n i)).toFrame (wireRack d ι B D (f.n i)).toFrame :=
  fun b => e.trueMat (fun x => (r x).actual i b) (B (f.n i)) (Calibration.Site b) (D (f.n i) b)

omit [Fintype ι] [DecidableEq ι] in
theorem Node.inner_dot (x : Node f P ι) (j : Coord ι) :
    ∀ᶠ i in f.V, Tendsto (fun b => x.actual i b j) cloud (𝓝 (x.site i j)) :=
  x.inner.mono fun _ hi => tendsto_pi_nhds.mp hi j

/-! ## Mode interface to Leakage -/

theorem Modes.tuned {n : ℕ} {η : ℝ} {D : ℕ → ℕ+}
    (h : Modes p n η D) (hη : 0 < η) :
    Leakage.Tuned (p.sky n) (fun b => D b) (η/2) (H p n) := by
  unfold Modes at h
  exact ⟨half_pos hη, H_pos p n,
    h.eventually (Icc_mem_nhds (half_lt_self hη) (show η < 4*(η/2) by linarith))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
