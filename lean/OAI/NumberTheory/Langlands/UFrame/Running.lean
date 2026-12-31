module

import OAI.CategoryTheory.Langlands.Catalog
import OAI.NumberTheory.Langlands.Wires.Running.RunMap
public import OAI.NumberTheory.Langlands.Brew
import OAI.NumberTheory.Langlands.UFrame.Raw
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Running the brew
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open scoped Ac
open Filter

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)
local notation "WW" => U.jarW P
local notation "SS" => U.store (fun i => Cloud.S (P i))
variable [U.JarFractions P]

abbrev page (B : Cloud) : Catalog where
  N := B.N
  σ := B.wireMass
  S := B.S
  D := _
  ob := B.W.wire
  active := B.R.active
  stored := B.R.stored
  handles := B.handles
  cost d := B.W.crk d
  cost_move d m X Y f := by
    rw [Wires.crk, Wires.crk, Wires.Running.coeff_move, Wires.Running.rk_move]
  cost_wr d X Y f Z := by
    rw [Wires.crk, Wires.crk, Wires.Running.coeff_wr, Wires.Running.rk_wr]
    rfl

abbrev chart : Catalog.Chart U (fun i => page (P i)) WW where
  play := U.jarMat P
  congr_ae := U.jarMat_congr_ae P
  play_wire := U.jarMat_wire P _ _
  play_seq := U.jarMat_seq P
  play_add := U.jarMat_add P
  cost := U.tendsto_crk_jarMat P
  weight := U.tendsto_jarW_rank P
  fraction := JarFractions.fraction

variable [(U.jarW P).Rich]

public theorem jarRunning_exists : ∃ R, U.JarRunning P R := by
  obtain ⟨R,h⟩ := (U.chart P).build
  have wh (X Y : U.Spool P) (f : U.JarRaw P X Y) (Z) :
      R.active.wr (U.jarMat P X Y f) Z =
        U.jarMat P _ _ fun i => (P i).R.active.wr (f i) (U.pass P i Z) :=
    h.wh X Y f Z
  have mv (m : ∀ i, (P i).S.Move) (X Y) (f : U.JarRaw P X Y) :
      R.stored.move (U.cls m) (U.jarMat P X Y f) =
        U.jarMat P X Y fun i => (P i).R.stored.move (m i) (f i) :=
    h.move m X Y f
  exact ⟨R, {
    handles := h.handles
    isHandle := h.handle
    induces := h.induces
    wr_map d X Y f Z := by
      choose g hg using fun i => (P i).W.lift (f i)
      rw [← funext hg, ← coeff_jarMat, ← Wires.Running.coeff_wr, wh, coeff_jarMat]
      simp only [Wires.Running.coeff_wr]
    move_map d X Y m f := by
      choose g hg using fun i => (P i).W.lift (f i)
      rw [← funext hg, ← coeff_jarMat, ← Wires.Running.coeff_move,
          mv, coeff_jarMat]
      simp only [Wires.Running.coeff_move]
  }⟩

end OAI.NumberTheory.Langlands.UFrame
