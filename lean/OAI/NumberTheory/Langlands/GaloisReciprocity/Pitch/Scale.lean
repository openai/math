module

public import OAI.NumberTheory.Langlands.UFrame.Real
public import OAI.Analysis.Langlands.GrowthBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

/-!
# P8 common physical scales

Shared forward and inverse, pressure + recurrence + plateau.
All slots for recurrence have these shapes;
the displayed bands are Ioc on the log-frequency axis. Ages are in
original units; horizontal density is frequency × age.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

/-- Scaling parameter. Entropy scale ≍ m¹⁰⁰,
epoch displacement ≍ m⁶⁵, log largest recurrence prime ≍ m⁷⁵. -/
structure Scale where
  m : ℕ

namespace Scale
variable (s : Scale)

/-- Real-cast. -/
def M : ℝ := s.m

def k : ℕ := s.m^100
def d : ℝ := Real.exp (-s.M/100)
def c : ℝ := s.d ^ 10
def Plo : ℝ := Real.exp s.M
def Phi : ℝ := Real.exp (s.M ^ 75)

lemma d_pos : 0 < s.d := Real.exp_pos _
lemma c_pos : 0 < s.c := pow_pos s.d_pos _

end Scale

def bandwidth : ℝ := 0.02

def finalBandwidth : ℝ := 0.01
abbrev Arc := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand bandwidth
/-- Constant age across location. -/
abbrev Box := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box bandwidth

namespace Scale

variable (s : Scale)

/-- Miniature panel length for recurrences and pulses. -/
def Mini (b : Arc) : Prop := s.d ≤ b.len ∧ b.len ≤ 2*s.d

/-- Medium (chamber or deep). -/
structure Mid (b : Box) : Prop where
  left : -(2*s.M^70) ≤ b.band.lo
  right : b.band.hi ≤ -(s.M^65/3)
  lower : 1 / s.M^2 ≤ b.band.lower * b.age
  upper : b.band.upper * b.age ≤ s.M^2

/-- Low. -/
structure Low (b : Box) : Prop where
  left : -(s.M^72) ≤ b.band.lo
  right : b.band.hi ≤ -(s.M^64)
  lower : s.c^2 ≤ b.band.lower * b.age
  upper : b.band.upper * b.age ≤ 2*s.c^2
  mini : s.Mini b.band

/-- High. -/
structure High (b : Box) : Prop where
  left : s.M^74 ≤ b.band.lo
  right : b.band.hi ≤ s.M^78
  age : b.age = 1
  mini : s.Mini b.band

/-- Epoch center index. Displace physical log frequencies by (-j log 2)
and scale final ages by 2^j. -/
def Candidate (j : ℕ) : Prop := s.m^65 ≤ j ∧ j ≤ 2*s.m^65

end Scale

open Filter

/-- Hyper scale. -/
structure Frame {I : Type} (U : UFrame I) where
  atIx : I → Scale
  huge : Huge (U.cls fun i => (atIx i).M)

namespace Frame
variable {I : Type} {U : UFrame I}

instance : CoeFun (Frame U) (fun _ => I → Scale) := ⟨atIx⟩

variable (s : Frame U)
def M : U.H ℝ := U.cls fun i => (s i).M

lemma m_huge : Huge s.M := s.huge

def k : U.H ℕ := U.cls fun i => (s i).k
def d : U.H ℝ := U.cls fun i => (s i).d
def c : U.H ℝ := U.cls fun i => (s i).c
def Plo : U.H ℝ := U.cls fun i => (s i).Plo
def Phi : U.H ℝ := U.cls fun i => (s i).Phi

lemma d_eq : s.d = (-s.M/100).exp := by unfold d M; ultra with i; rfl
lemma c_eq : s.c = s.d^10 := by unfold c d; ultra with i; rfl
lemma Plo_eq : s.Plo = s.M.exp := rfl
lemma Phi_eq : s.Phi = (s.M^75).exp := by unfold Phi M; ultra with i; rfl

end Frame

/-- Standard lower bound on band length. -/
def Wide {I : Type} (U : UFrame I) (b : I → Arc) : Prop :=
  1 ≼ₙ U.cls (fun i => (b i).len)

namespace Frame
variable {I : Type} {U : UFrame I} (s : Frame U)


def Mini (b : I → Arc) : Prop := ∀ᶠ i in U.f, (s i).Mini (b i)

def Mid (b : I → Box) : Prop := ∀ᶠ i in U.f, (s i).Mid (b i)

def Low (b : I → Box) : Prop := ∀ᶠ i in U.f, (s i).Low (b i)

def High (b : I → Box) : Prop := ∀ᶠ i in U.f, (s i).High (b i)

end Frame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
