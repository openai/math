module

public import OAI.NumberTheory.Langlands.UFrame.Jar

/-!
# Raw matrix operations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.UFrame

open Depths Filter
open scoped Ac Topology

variable [Serre.Available.{0}] [DepthStepping.{0,0}]
variable {I : Type} (U : UFrame I) (P : I → Cloud)

abbrev JarRaw (X Y : U.Spool P) :=
  ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y)

section

variable (X Y Z : U.Spool P)
  (f g : ∀ i, (P i).W.Mat (U.pass P i X) (U.pass P i Y))

theorem jarMat_wire (a : Mor X Y) :
    U.jarMat P X Y (fun i => (P i).W.wire.map ((U.pass P i).map a)) =
    (U.jarW P).wire.map a := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_wire, jarW_map, coeff_jarMat]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_wire ..

theorem jarMat_seq (k : ∀ i, (P i).W.Mat (U.pass P i Y) (U.pass P i Z)) :
    U.jarMat P X Z (fun i => f i ≫ₐ k i) = U.jarMat P X Y f ≫ₐ U.jarMat P Y Z k := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_seq, coeff_jarMat, coeff_jarMat, coeff_jarMat, ← ULPlan.map_seq]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_seq ..

theorem jarMat_add :
    U.jarMat P X Y (fun i => f i + g i) = U.jarMat P X Y f + U.jarMat P X Y g := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_add, coeff_jarMat, coeff_jarMat, coeff_jarMat, ← ULPlan.map_add]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_add ..

theorem jarMat_aid :
    U.jarMat P X X (fun i => aid ((P i).W.wire (U.pass P i X))) =
    aid ((U.jarW P).wire X) := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_aid, coeff_jarMat, ← (U.jar P).map_aid]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_aid ..

theorem jarMat_zero : U.jarMat P X Y (fun _ => 0) = 0 := by
  apply Wires.coeff_ext
  intro d
  rw [Wires.coeff_zero, coeff_jarMat, ← (U.jar P).map_zero]
  exact (U.jar P).map_congr _ _ fun i => (P i).W.coeff_zero ..

theorem jarMat_congr (h : ∀ i, f i = g i) : U.jarMat P X Y f = U.jarMat P X Y g :=
  congrArg _ (funext h)

theorem jarMat_congr_ae (h : ∀ᶠ i in U.f, f i = g i) : U.jarMat P X Y f = U.jarMat P X Y g := by
  apply Wires.coeff_ext
  intro d
  rw [coeff_jarMat, coeff_jarMat]
  exact (U.jar P).map_congr_ae _ _ (h.mono fun _ hi => by rw [hi])

theorem tendsto_crk_jarMat (d : ℝ) :
    Tendsto (fun i => (P i).W.crk d (f i)) U.f
      (𝓝 ((U.jarW P).crk d (U.jarMat P X Y f))) := by
  rw [Wires.crk, coeff_jarMat]
  exact (U.jar_transfers P).rk ..

end

theorem jarMat_neg (X Y : U.Spool P) (f : U.JarRaw P X Y) :
    U.jarMat P X Y (fun i => -f i) = -U.jarMat P X Y f := by
  rw [← add_left_inj (U.jarMat P X Y f), neg_add_cancel,
    ← jarMat_add, ← jarMat_zero]
  exact U.jarMat_congr P _ _ _ _ fun i => neg_add_cancel _

/-- Fractions condition. -/
class JarFractions : Prop where
  fraction (X Y : U.Spool P) (f : (U.jarW P).Mat X Y) :
    ∃ a b, (U.jarMat P X X a).IsIso ∧ U.jarMat P X X a ≫ₐ f = U.jarMat P X Y b

end OAI.NumberTheory.Langlands.UFrame
