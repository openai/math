module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension

/-!
# Geometry of port layouts
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PortLayout

theorem rad_emb {m n : PortLayout} (f : m.port → n.port)
    (hf : ∀ y a b, n.net.rel y (f a) (f b) → m.net.rel y a b) :
    m.rad ≤ n.rad := by
  rw [rad_le_iff]
  intro y hy
  apply n.le_rad
  rw [mem_sites] at hy ⊢
  refine hy.imp_right ?_
  rintro ⟨a,b,h⟩
  exact ⟨f a, f b, mt (hf y a b) h⟩

theorem rad_prod_l (m n : PortLayout) : m.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (x, Classical.ofNonempty)) (fun _ _ _ h => h.1)

theorem rad_prod_r (m n : PortLayout) : n.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (Classical.ofNonempty, x)) (fun _ _ _ h => h.2)

theorem rad_piece {I : Type} [Fintype I] [Nonempty I]
    (m : I → PortLayout) (i : I) : (m i).rad ≤ (sigma m).rad :=
  rad_emb (tag m i) (fun y a b => (tag_rel m i a b y).mp)

theorem tag_sites_le {I : Type} [Fintype I] [Nonempty I]
    (m : I → PortLayout) {y : ℝ} (hy : y ∈ tagSites m) : |y| ≤ (sigma m).rad := by
  obtain ⟨i,hi⟩ := (mem_tagSites m).mp hy
  exact ((m i).le_rad hi).trans (rad_piece m i)

end PortLayout

variable {X Y Z : Type}

namespace Gen

variable [Fintype X] [Nonempty X]

theorem pulse_prod [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (net : Layout ℝ X) (web : Layout ℝ Y) :
    (pulse net).prod (pulse web) = pulse (net.prod web) := by
  unfold pulse prod
  congr 1
  exact one_kronecker_one

theorem wire_pulse [DecidableEq X] (w : ℝ) :
    wire w X = pulse (.atom w X) := by
  unfold wire pulse
  congr!

end Gen
