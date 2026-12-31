module

public import OAI.NumberTheory.Langlands.Rack.LimitAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Conductor

/-!
# Stretching tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Rack

namespace Conductor

variable {C : Ac.{0}} [Tensor C] [Rows C] {η : ℝ} {d : Split η}
  {S T : LMS C} {k : ℝ}

def Stretches (c : Conductor d S) (c' : Conductor d T)
    (r : LMS.Resize (0 : S.Section) k T) : Prop :=
  ∀ {A} {x : d.B → S A} {y : S A}, c.Has x y → c'.Has (fun i => r (x i)) (r y)

theorem stretch [LimitAPI] (c : Conductor d S) (r : LMS.Resize (0 : S.Section) k T) :
    ∃ c', c.Stretches c' r := by
  obtain ⟨c', h⟩ := obtain_le (LimitAPI.joint_resize r c.max.1)
  refine ⟨c', fun {A} {x} {y} ticket => h A ⟨_, ticket, ?_⟩⟩
  funext i
  rcases i with _|(_|_)
  · rfl
  · rfl
  · exact r.map_center _

end Conductor

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
