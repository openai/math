module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Round
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Inlay


/-!
# Displaying an overlay challenge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

variable {J : Type} [Fintype J]

namespace Round
open Sum Classical
variable {C : Coin T J} (r : Round C)

open Board Badge Ctx

private lemma place_plain :
    ((scene T).rel r.m).tensor ⊤ = r.stage.eval r.plain := by
  rw [rel,tensor_left _ (C.board.copies r.w),stage,flat_eval]
  simp only [plain,play,relabel_bar]
  rfl

private lemma place_mark (i) :
    Badge.place
      ((Emb.refl (.leaf r.m.amb)).pair (Emb.leaf (Build.cells C.pay r.w) i))
      id (C.badge.solo r.m (r.f i)) =
        r.stage.eval (r.localMark i) := by
  rw [C.solo,place_one,stage,flat_eval]
  simp only [localMark,plain,play,Rule.relabel_inf,relabel_bar,C.relabel_mark]
  rfl

private lemma place_bridge {i k} (n : i ≠ k) :
    Badge.place
      (((Emb.leaf (Build.cells C.pay r.w) i).join
        (Emb.leaf (Build.cells C.pay r.w) k) (fun _ _ ↦ n)).trans (.inr (.leaf r.m.amb) _))
      id C.badge.stitch =
        r.stage.eval (C.bridge (r.at_ i) (r.at_ k)) := by
  refine (place_pair (deck r.m) C.board r.w n (C.bridge _ _)).trans ?_
  rw [stage,flat_eval,C.relabel_bridge,C.relabel_bridge]
  rfl

open Finset

lemma display :
    r.result = (r.stage.eval r.plain ⊓ univ.inf (fun i ↦ r.stage.eval (r.localMark i))) ⊓
      univ.inf (fun i ↦ r.stage.eval (r.connector i)) := by
  rw [inf_assoc, ← Finset.inf_inf]
  unfold result overlay
  refine congrArg₂ (· ⊓ ·) r.place_plain (congrArg _ (funext fun i ↦ ?_))
  refine congrArg₂ (· ⊓ ·) (r.place_mark i) ?_
  dsimp only
  rw [connector]
  split
  · rename_i n; exact r.place_bridge n
  · rename_i n; rw [ite_eq_left (not_not.mp n), Board.top]

end Round
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
