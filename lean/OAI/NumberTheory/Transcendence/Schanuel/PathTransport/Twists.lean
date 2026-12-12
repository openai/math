module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Permutations
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Vertices
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Modes
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection

/-!
# Arithmetic data for path approximations

The auxiliary vertices have bounded heights and admit Galois comparisons
with vertices near a prescribed starting point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Calibration Filter Topology

variable {p : Plan}

/-- The path-wire rack with the natural word label type. -/
abbrev pathRack (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ → ℕ) : Rack :=
  fun n => Presentation.Reg.mkOf fun b => Calibration.Site b → ComplexDigits (B n) (Ix d ι)

/-- Bandwidth cutoff. -/
def BandFits (p : Plan) (B : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, (B n : ℝ) ≤ C * Real.log (p.K n)

/-- Twist permutations at bus level (not word level).
They are meant to be Galois actions on path coordinates. -/
abbrev Twists (f : SelectedScales p) (d : ℕ) (ι : Type) (B : ℕ → ℕ) :=
  ∀ i : f.I, p.P → Equiv.Perm (ComplexDigits (B (f.n i)) (Ix d ι))

variable {P : Pole} {ι : Type}

def Vertex.HasHeight (X : Vertex P ι) (μ : Places.Law) (h : ℝ) : Prop :=
  ∀ j, μ.h (X.z j) ≤ h ∧ μ.h (X.slope j) ≤ h

section

variable [Fintype ι] [DecidableEq ι]

structure Propagates (f : SelectedScales p) (d : ℕ) (B : ℕ → ℕ)
    (X : Vertex P ι) (tw : Twists f d ι B)
    (Y : ℕ → Vertex P ι) (Z : f.I → p.P → ℕ → Vertex P ι) : Prop where
  height : ∀ᶠ n in p.U, (Y n).HasHeight (p.μ n) (p.h n)
  tendsto (s) : Tendsto (fun a => Z a.1 s a.2) (Filter.curry f.V cloud) (𝓝 X)
  fast (s) (c : ℝ) (hc : 0 < c) : ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    dist (Z i s b).state X.state ≤ Real.exp (-c * p.K (f.n i))
  matched (s) : ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    f.σ i s b Complex.I = Complex.I ∧
    Vertex.Rel (f.σ i s b) (Y (f.n i)) (Z i s b) ∧
    galBase d (B (f.n i)) (f.σ i s b) (Y (f.n i)).site (Z i s b).site = tw i s

def Seed (f : SelectedScales p) (d : ℕ) (B : ℕ → ℕ)
    (X : Vertex P ι) (tw : Twists f d ι B) : Prop :=
  ∃ Y Z, Propagates f d B X tw Y Z

/-- Repeat bus action on the word. -/
abbrev wordTwist {d : ℕ} {B : ℕ → ℕ} {f : SelectedScales p}
    (tw : Twists f d ι B) (i : f.I) (s : p.P) (b : ℕ) :
    Equiv.Perm (pathRack d ι B (f.n i) b) :=
  replicated (Calibration.Site b) (tw i s)

end

/-! ## Phase in a vertex -/

theorem tendsto_outer : Tendsto outer atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
    (tendsto_id.const_mul_atTop (show (0:ℝ) < 4 by norm_num)).atTop_div_const (by norm_num : (0:ℝ) < 5)

theorem tendsto_phase {A : Type*} {l : Filter A} {n} (hn : Tendsto n l p.U)
    (w : Waist p) (q : A → Phase) :
    Tendsto (fun a => Phase.z (w.S (n a)) (q a)) l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _)
      (fun _ => Phase.norm_z_le (w.S_pos _).le _)
      (tendsto_outer.comp (w.S_grows.comp hn))

noncomputable abbrev Vertex.nominal (X : Vertex P ι) (w : Waist p) (n : ℕ) (q : Phase) :
    Holonomy.Site P ι :=
  X.eval (Phase.z (w.S n) q)

theorem Vertex.tendsto_nominal (X : Vertex P ι) (f : SelectedScales p) (w : Waist p) (q : f.I → Phase) :
    Tendsto (fun i => X.nominal w (f.n i) (q i)) f.V (𝓝 X.site) :=
  Vertex.tendsto_eval tendsto_const_nhds (tendsto_phase f.tendsto w q)

theorem BandFits.width_bound {B} (h : BandFits p B) (J : Type) [Finite J] :
    ∃ C : ℝ, ∀ᶠ n in p.U, width (ComplexDigits (B n) J) ≤ C * Real.log (p.K n) := by
  obtain ⟨C,h⟩ := h
  refine ⟨Nat.card J * (2*C*Real.log 2), h.mono fun n hn => ?_⟩
  rw [ComplexDigits.width_eq, mul_assoc _ _ (Real.log (p.K n)), mul_right_comm _ (Real.log 2), mul_assoc 2 C]
  gcongr

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
