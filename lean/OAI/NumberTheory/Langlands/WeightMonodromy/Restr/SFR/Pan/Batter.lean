module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Blend
public import OAI.NumberTheory.Langlands.UFrame.Scale
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Pan.Tray
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Existence of blends in scaled categorical ultralimits
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Pan
open Filter
open scoped Topology

variable {M : Type} [Serre.Available.{0}]
  (U : UFrame (Pan M)) {C : Ac.{0}} [Abel C] [Measured C]
  (X Y Z : Rack M C)

local notation "P" => U.rankScale k pos (fun _ => C)

private def obj : (P).cat :=
  (P).obj (fun F => F.tray X)
    (X.bounded.imp fun d h => Eventually.of_forall fun F => F.tray_len X d h)

private def image (p : M → M) (f : X.Arrows Y p) : Mor (obj U X) (obj U Y) :=
  (P).map _ _ fun F => F.act X Y p f

private def subMap : BoundedLatticeHom X.Subs (Sb (obj U X)) :=
  ((P).subHom _).comp
    { toFun := fun S F => F.sub X S
      map_top' := funext fun F => map_top (F.sub X)
      map_bot' := funext fun F => map_bot (F.sub X)
      map_inf' := fun _ _ => funext fun F => map_inf (F.sub X) _ _
      map_sup' := fun _ _ => funext fun F => map_sup (F.sub X) _ _ }

variable [Add M]

private theorem seq (h : Foelner U) {p q : M → M} (hp : Offset p) (f g) :
    image U X Y p f ≫ₐ image U Y Z q g =
      image U X Z (fun i => q (p i)) (fun i => f i ≫ₐ g (p i)) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨d, hd⟩ := X.bounded
  have h0 : Tendsto (fun F => F.loss p * d) U.f (𝓝 0) := by
    rw [funext ha]
    simpa only [zero_mul] using (h a).mul_const d
  erw [image, image, image, ← ULPlan.map_seq, ← sub_eq_zero, ← ULPlan.map_sub]
  refine (len_faithful _).rk_eq_zero.mp
    (le_antisymm ?_ ((len _).rk_nonneg _))
  exact le_of_tendsto_of_tendsto' (U.rankScale_rk ..) h0 fun F =>
    F.seq_error X Y Z p q f g d hd

public theorem exists_blend (h : Foelner U) : Nonempty (Blend M C (P).cat) := by
  refine ⟨{ obj := obj U, image := image U, sub := subMap U,
            image_aid := ?_, seq := ?_, ker_id := ?_, push_id := ?_, compare := ?_ }⟩
  · intro X
    rw [image, ← (P).map_aid]
    exact (P).map_congr _ _ fun F => F.act_aid X
  · intro X Y Z p q hp _
    exact seq U X Y Z h hp
  · intro X Y f
    erw [image, ← (P).sub_ker]
    exact (P).sub_congr _ fun F => F.ker_id X Y f
  · intro X Y f S
    change (image U X Y _ f).push ((P).sub _ (fun F => F.sub X S)) = _
    erw [image, ← (P).sub_push]
    exact (P).sub_congr _ fun F => F.push_id X Y f S
  · intro X Y S T d hd
    exact le_of_tendsto_of_tendsto'
      (U.rankScale_sb k pos _ (obj U X) fun F => F.sub X S)
      ((U.rankScale_sb k pos _ (obj U Y) fun F => F.sub Y T).add_const d)
      fun F => F.compare X Y S T d hd

end Pan
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
