module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Backend
public import OAI.NumberTheory.Langlands.Mills
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.Portrait.PortraitFace

/-!
# Lower mesh estimate: scalar backend ABI

Paper 4 `rates:lower`. A panorama of sample directions at a common
probe yields linearly many ranks after taking the specialization of
each generic cut separately.

Success constant per sample = `Backend.alpha`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mesh

open CategoryTheory.Langlands

open scoped Ac Topology
open Real Filter EN

variable [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}]

def PanoramaBound (I : Type) [Fintype I] (g : ℕ) (ε μ a B : ℝ) (m : Micro) : Prop :=
  ∀ {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {q : Vocalist R p C},
    q.Valid →
    ∀ {X : Type} [Fintype X] {n : I → ℕ} {L : Strip n g X}
      {P : Rig n g q.geo X} {u : Riff q.geo X},
      L.Good m μ → Panorama P u L m a →
      (Fintype.card X : ℝ) ≤ exp (m.lg ^ 20) →
      ∀ {A : FB C} (d : Portrait (q.vocal.draw u.b) A) {s : ℝ}, |s| ≤ B →
        (1 - ε) * m.leafTail s * Fintype.card X * Backend.alpha I g μ ≤
          rk (⨆ i, d.face ((q.vocal.score (u.beam i).dir).ge (m.peak ^ 2 + s)))

def PanoramaAPI : Prop :=
  ∀ (I : Type) [Fintype I] (g : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ a : ℝ, 0 < a ∧ a < μ ∧
      ∀ B : ℝ, ∀ᶠ m in comap Micro.M atTop, PanoramaBound I g ε μ a B m

end OAI.NumberTheory.Langlands.LatticeModifications.Mesh
