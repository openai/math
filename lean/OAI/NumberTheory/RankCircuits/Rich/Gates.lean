module
public import OAI.NumberTheory.RankCircuits.Rich.Plots

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

universe u v

attribute [rich_side] Pt.d_nonneg Pt.norm_nonneg Pt.owe_nonneg Pt.tail_nonneg

def gates {α : Type u} {β : Type v} (dom : α → A.Obj) (t : Club β)
    (f : ∀ a, (dom a).Pt → β) : Space :=
  (Club.guard (X := fun a => (dom a).Pt)
    (A.ptClub.map (fun p => ⟨_,p.2⟩)) (t.map (fun p => f _ p.2))).space

end OAI.NumberTheory.RankCircuits.Arena
