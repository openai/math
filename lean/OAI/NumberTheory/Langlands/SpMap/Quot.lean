module

public import OAI.NumberTheory.Langlands.Obs.Relation
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Rank quotient of an observation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.SpMap

open scoped Ac

variable {C : Ac} {X : C} {G : Type} [Ring G] [PartialOrder G]
variable {S T : PP C} {L : S.Length G} {M : T.Length G}
variable {A B : RankPP C G} (o : SpMap S.toRawPP T.toRawPP)
variable (Q : RankQuot L A) (R : RankQuot M B)
variable {s : G} (hs : 0 ≤ s) (ho : o.Scales L M s)

include hs ho in
theorem isRel_quot :
    Obs.IsRel A B s (fun p q => ∃ x, Q x = p ∧ R (o.sp x) = q) where
  nonneg := hs
  bot := ⟨⊥, by simp⟩
  top := ⟨⊤, by simp⟩
  len := by rintro _ _ _ ⟨x,rfl,rfl⟩; rw [R.len_app, Q.len_app, ho]
  map_sup := by
    rintro _ _ f _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    rw [← Q.app_map, ← Q.app_sup, ← R.app_map, ← R.app_sup, Q.len_app, ← ho, ← R.len_app]
    exact B.strict.mono (R.toHom.mono
      (sup_le (o.inc f le_sup_left) (o.mono le_sup_right)))

noncomputable def quot : Obs A B :=
  (o.isRel_quot Q R hs ho).obs (fun _ p => by
    obtain ⟨x,rfl⟩ := Q.surj p
    exact ⟨_,x,rfl,rfl⟩)

@[simp] theorem quot_app (x : S.pred X) :
    (o.quot Q R hs ho).sp (Q x) = R (o.sp x) :=
  (o.isRel_quot Q R hs ho).obs_eq _ ⟨x,rfl,rfl⟩

@[simp] theorem quot_scale : (o.quot Q R hs ho).scale = s := rfl

end OAI.NumberTheory.Langlands.SpMap
