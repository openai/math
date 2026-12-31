module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Pilot
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# Ordinary window seeds from the seam

Law to be established by concrete-energy arguments. See W3.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square EN Thread Lab

variable {K : Type} [NormedField K] {T : Thermal K} {G : Geo finiteKit}

structure SensorSeedLaw (C : Input T G) : Prop where
  /-- Emission at a fresh sensor's floor. -/
  low (X : L) {q y} (hy : T.Slot q y)
      {I g} (hn : Narrow (Real.log q) I) (hg : Mask g I) :
    LowAll (C.ray X 0 g y) 0

  /-- A ceiling lens. -/
  ceiling (A : AL) {q y} (hy : T.Slot q y)
      {I f} (hn : Narrow (Real.log q) I) (hf : Mask f I)
      {d} (hd : EnergyLE f d)
      {u} (hu : IsTap u) (h₀ : ∀ᵐ a ∂ω, 0 ≤ u a)
      (h : ∀ᵐ x ∂rays, f x ≤ u x.1)
      (carry : ∀ i, ∀ a b : A, ‖y i (a+b) - y i a - y i b‖ ≤ Real.exp (-d)) :
    Emits A (C.lens A.lab u) (C.ray A.lab 0 f y)

  /-- The scalar braid (easy inclusion in the pull rule), also allowing a
  warmer body on the input so we get the order comparison across floors. -/
  braid (X : L) (A : AL) (w : X → A)
      {q y q' z} (hy : T.Slot q y) (hz : T.Slot q' z)
      {I} (hn : Narrow (Real.log q) I) (hn' : Narrow (Real.log q') I)
      {f g} (hf : Mask f I) (hg : Mask g I)
      {d} (hd : EnergyLE f d)
      {k} (hk : 0 ≤ k) (c : K) (hc : ‖c‖ = Real.exp (-k))
      (carry : ∀ i x a, ‖z i (a + w x) - z i a - c * y i x‖ ≤ Real.exp (-d))
      {s} (hs : 0 ≤ s)
      (h : ∀ᵐ x ∂rays, f x ≤ g x + s + k / radius x) :
    Emit A ⟨w,True.intro⟩ (warm (C.ray X 0 g y) s) (C.ray A.lab 0 f z)

  /-- Scalar braid, reverse ingredient: split middle. -/
  bend (X : L) (A : AL) (w : X → A)
      {q y q' z} (hy : T.Slot q y) (hz : T.Slot q' z)
      {I} (hn : Narrow (Real.log q) I) (hn' : Narrow (Real.log q') I)
      {f} (hf : Mask f I)
      {d} (hd : EnergyLE f d)
      {k} (hk : 0 ≤ k) (c : K) (hc : ‖c‖ = Real.exp (-k))
      (carry : ∀ i x a, ‖z i (a + w x) - z i a - c * y i x‖ ≤ Real.exp (-d)) :
    let H := (1/2 : ℝ) • fade k f
    let e := shear A (⟨w,True.intro⟩ : Lab.Map X A.lab)
    let p := (0 : State G X) ⊗ₑ C.ray A.lab 0 f z
    interp p (push e.symm p) (1/2) =
      C.ray X 0 H y ⊗ₑ C.ray A.lab 0 (f-H) z

  /-- Fresh product rule, only needed on a single blade, with the same
  fresh slot, and a sufficient precision bound. -/
  product (A : AL) (w : A → A → A)
      {q y} (hy : T.Slot q y)
      {R u M s t} (hs : Permit R u M q s) (ht : Permit R u M q t)
      (carry : ∀ i a b c,
        ‖y i (a + w b c) - y i a - y i b * y i c‖ ≤ Real.exp (-(M*R))) :
    let P := fun h => C.ray A.lab 0 (blade R u h) y
    Emit A (⟨fun x => w x.1 x.2,True.intro⟩ : Lab.Map (A.lab.prod A.lab) A.lab)
      (P s ⊗ₑ P t) (P (s+t))

class RayAPI : Prop where
  /-- Lens order. -/
  lens {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
      (C : Input T G) {u v} (hu : IsTap u) (hv : IsTap v)
      (h : v ≤ᵐ[ω] u) (A : AL) :
    Emits A (C.lens A.lab u) (C.lens A.lab v)

  sensor {K : Type} [NormedField K] [IsUltrametricDist K]
      {T : Thermal K} (r : T.Rated) {G : Geo finiteKit}
      (C : Input T G) :
    SensorSeedLaw C

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
