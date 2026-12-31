module

public import OAI.NumberTheory.Langlands.ScoreTensorSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Mesh.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.Backend
public import OAI.NumberTheory.Langlands.Mills

@[expose] public section

noncomputable section

/-!
# Tangent flags for lower mesh

A `Wand` provides at each riff probe an ambient ranked lattice
and a Gaussian log map to score space. Tensor law at tested points
only (actual beam rays, from that probe).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open ProbabilityTheory Filter Mesh EN
open scoped _root_.Topology

structure Crayon {X : Type*} [MetricSpace X] (o : X)
    (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L] where
  log : X → Score2 L
  law (x : X) : (log x).law = gaussianReal 0 (dist x o ^ 2).toNNReal
  lip (x y) : dist (log x) (log y) ≤ dist x y
  radial (x : X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    log (interp o x t) = (log x).scale t
  lim (x y : X) :
    Tendsto (fun t : ℝ => dist (interp o x t) (interp o y t) / t)
      (𝓝[>] 0) (𝓝 (dist (log x) (log y)))
  slope (x : X) (ξ : Tits X) :
    Tendsto (fun t : ℝ => Rates.beta ξ o (interp o x t) / t)
      (𝓝[>] 0) (𝓝 (pairing (log x) (log (ξ.ray o 1))))

variable {K : LabelKit} {G : Geo K} {X : Type}

structure Plate (u : Riff G X) where
  L : Type
  [lattice : CompleteLattice L]
  [ranked : Ranked L]
  [cuts : CutOK L]
  c : Crayon u.b L

attribute [instance] Plate.lattice Plate.ranked Plate.cuts

def Plate.light {u : Riff G X} (P : Plate u) (i : X) :=
  P.c.log ((u.beam i).dir.ray u.b 1)

structure Wand (G : Geo K) (X : Type) where
  p (u : Riff G X) : Plate u
  mix (u v w : Riff G X) (h : u.song + v.song = w.song) :
    ∃ B : IndepPair (p u).L (p v).L (p w).L,
      ∀ i, B.tensor2 ((p u).light i) ((p v).light i) = (p w).light i

end OAI.NumberTheory.Langlands.LatticeModifications.Palette

/-!
# Lower mesh core claim

Intermediate statement for `PanoramaAPI`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palette

open Mesh EN Filter Real
open scoped _root_.Topology

def Master : Prop :=
  ∀ (I : Type) [Fintype I] (g : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∃ a : ℝ, 0 < a ∧ a < μ ∧
      ∀ B : ℝ, ∀ᶠ m in comap Micro.M atTop,
        ∀ {K : LabelKit} {G : Geo K} {X : Type} [Fintype X] (W : Wand G X)
          {n : I → ℕ} {L : Strip n g X} {P : Rig n g G X} {u : Riff G X},
          L.Good m μ → Panorama P u L m a →
          (Fintype.card X : ℝ) ≤ exp (m.lg ^ 20) →
          ∀ {s : ℝ}, |s| ≤ B →
            (1 - ε) * m.leafTail s * Fintype.card X * Backend.alpha I g μ ≤
              rk (⨆ i, ((W.p u).light i).ge (m.peak ^ 2 + s))

end OAI.NumberTheory.Langlands.LatticeModifications.Palette
