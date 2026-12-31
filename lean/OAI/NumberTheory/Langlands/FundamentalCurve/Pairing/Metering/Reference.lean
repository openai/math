module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.AlignPowers.GameAlign
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Snap
public import OAI.NumberTheory.Langlands.Harmonic.WeightPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder

/-!
# Reference comparisons

A criterion for the upper argument of §§16–17: alignment after subtracting a
reference for nonnegative short smooth graph profiles with matched tensors, with
common bounds. See `Metering.Refs`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Permission TimeGroup CompactlySupported
open scoped PTensor

namespace Metering
@[expose] public section

/-- Manufactured graph profiles for reference comparisons. -/
structure Brief {G : Type} [TopologicalSpace G] [Group G] (l : ℝ)
    (b : C_c(TimeGroup G, ℝ)) : Prop where
  nn : 0 ≤ b
  smooth : CylSmooth b
  short : ∃ s, ∀ x ∈ tsupport b, x.1.toAdd ∈ Set.Ioo s (s + l)

variable {k : Type} [Field k] [Points k] {K : Kit k}
variable (m : Metering K)
variable {U : Set K.G.Z} (hU : IsOpen U)
local notation "P" => pair U hU
local notation "S₂" => Fin 2

section
variable (K)
omit [Points k]

def minusLM {A B : Type} [AddCommMonoid A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (f g : A →ₗ[ℝ] B) := f - g

/-- The graph profile, balanced on the first leg only. -/
def tilt (p : C_c(K.G.Pt, ℝ)) :
    CcOn U →ₗ[ℝ] (P).Dvs K.G.Pt :=
  minusLM (B := (P).Dvs K.G.Pt) ((P).graph _ PairIdx.two) <|
    ((P).unary _ (0 : S₂)).comp ((graphMu.comp (CcOn U).subtype).smulRight p)

lemma tilt_apply (p : C_c(K.G.Pt, ℝ)) (b : CcOn U) :
    tilt K hU p b = (P).graph _ PairIdx.two b -
      (P).unary _ (0 : S₂) (graphMu b.val • p) := rfl

variable {f : K.G.Z} (hf : f ∉ U)

/-- Reference tensor. -/
def rt : K.H ⊗π[ℝ] K.H →L[ℝ] K.T 2 :=
  Tens.pair (0 : S₂) 1 - K.H.pullTens (snap hU hf).sub ∘L Tens.pair (0 : S₂) 1

/-- Reference profile. -/
def rp (p : C_c(K.G.Pt, ℝ)) : CcOn U →ₗ[ℝ] (P).Dvs K.G.Pt :=
  minusLM (B := (P).Dvs K.G.Pt) (tilt K hU p) <| (K.G.divPull (snap hU hf)).comp (tilt K hU p)

lemma rt_apply (t) :
    rt K hU hf t = Tens.pair (0 : S₂) 1 t -
      K.H.pullTens (snap hU hf).sub (Tens.pair (0 : S₂) 1 t) := rfl

lemma rp_apply (p b) :
    rp K hU hf p b = tilt K hU p b - K.G.divPull (snap hU hf) (tilt K hU p b) := rfl

end

/-- Comparisons uniform over a given compact. -/
def AtRef {f : K.G.Z} (hf : f ∉ U) (p : C_c(K.G.Pt, ℝ)) (C : Set K.G.Z) (l : ℝ) : Prop :=
  ∃ s ρ, 0 ≤ ρ ∧ (K.g.powerOrders false K.s true P).Fits s ρ ∧
    ∀ (b : CcOn U), Brief l b.val → tsupport b.val ⊆ C →
    ∀ t, crossProj K.H.quat t = -((2:ℝ)⁻¹ • graphOpR K.H b.val) →
      Aligns (K.g.powerOrders false K.s true P) (K.g.board false true _)
        (K.full (K.ord 2)) m s ρ (rt K hU hf t) (rp K hU hf p b)

/-- Short-profile reference criterion. -/
def ShortRefs (p : C_c(K.G.Pt, ℝ)) : Prop :=
  ∃ l : ℝ, 0 < l ∧
    ∀ {U : Set K.G.Z} (hU : IsOpen U) {f} (hf : f ∉ U),
    ∀ C, IsCompact C → C ⊆ U → m.AtRef hU hf p C l

/-- Short-profile reference criterion with a degree-one choice. -/
def Refs (d₀ : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ p, d₀ p = 1 ∧ m.ShortRefs p

end

end Metering

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
