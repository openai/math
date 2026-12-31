module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Mortar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.ChipRules
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Shape
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
Global ranks after pasting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {V A G : Type}
  (D : Diagram C V (Option A) G) (W : World V (Option A) G)

def mason : Layer D G where
  g v := mortar (D.loc v) W v

namespace mason

open Chips
variable (x : Option A → ℝ) (a : V → ℝ)

private theorem part_push (v w J t) :
    (D.read v x a (a v) (a v + t)).push ((mason D W).g v x w J (a v) (a v + t)) =
      Finset.univ.sup fun i =>
        (D.test v x a (W.hub v x) w (part J i) (a v) (a v + t)).range := by
  simp only [mason, mortar, push_finset, Diagram.test, spot, Mor.range_seq]

variable [Measured C] {ι : Type} [Fintype ι]
  (v : ι → V) (w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ)

private theorem rank_flat :
    (mason D W).rank x a v w J t =
      D.rank x a (fun i => v i.1) (fun i => W.hub (v i.1) x)
        (fun i => w i.1) (flat J) (fun i => t i.1) := by
  rw [Layer.rank, Layer.joint, Diagram.rank, sup_sigma]
  simp only [part_push, flat]

variable [Fintype V]

theorem sum_bound (w) (J : Band G) (t : V → ℝ) :
    (mason D W).rank x a id (fun _ => w) (fun _ => J) t ≤
      ∑ i, D.rank x a id (fun v => W.hub v x) (fun _ => w) (fun _ => part J i) t := by
  rw [Layer.rank, Layer.joint]
  simp only [part_push]
  rw [Finset.sup_comm]
  exact sb_finset_le ..

variable {D W x a v w J t}

theorem translate [Fintype A] (h : D.Valid W) (span : W.span = 1/10)
    (hx : 0 ≤ width x) {b} (hab : W.degree a = W.degree b) (hw : 0 ≤ w) :
    (mason D W).rank x a v w J t = (mason D W).rank x b v w J t := by
  rw [rank_flat, rank_flat]
  refine h.translate hx hab _ _ _ _ _ (fun _ => le_rfl) (fun i => hw i.1) (fun i => ?_)
  rw [World.Short, span]
  exact Chips.thin ..

end mason
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
