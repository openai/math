module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess

/-!
# Skaters

The cold gallery, with leader pricing stationed on the marked patch.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Terrain Supply Rates Wall Drift _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}]
  {a a' : Antenna S B b f t}


variable (a a')

def Skaters : Prop :=
  ∀ (R : Finset a.s.shore.Coast), (R : Set a.s.shore.Coast).Pairwise Shape.Coast.Apart →
  ∀ (z μ : ℝ), a.s.u < μ →
    ∃ W₀ : ℝ, ∀ (D : Dress), W₀ ≤ D.W → a.s.Wears D → a'.s.Wears D →
      ∀ (T : Tray a.l a.s.shore) V, T.Spaced R V →
      ∀ k, T.foot k = a.s.blot.foot a.l →
      ∃ G : Show S f D, a.Good a' G z ∧
        ∀ P, a.Watches G P → ∀ d' W : ℝ, 0 < W →
          ∃ᶠ u in 𝓝[>] (0:ℝ), P.Credit T k d' u W μ

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
