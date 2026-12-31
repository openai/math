module

public import OAI.NumberTheory.Langlands.WireSys.Recipe
public import OAI.NumberTheory.Langlands.WireSys.Image

/-!
# Inputs for finite expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac.{0}} [Tensor C] {S T : WireSys C} {J : Type} {X : C}

namespace Recipe

/-- All constants come from designated sources. -/
def Uses (u : J → S.Sub) : {X : C} → S.Recipe J X → Prop
  | _, input j p => (u j).mem p
  | _, bot | _, top => True
  | _, inf p q | _, sup p q => p.Uses u ∧ q.Uses u
  | _, map _ p | _, pre _ p | _, cyl _ p => p.Uses u

/-- Values of finite expressions with constants in designated sources. -/
def values (v : J → S.Emb T) (u : J → S.Sub) : T.Sub where
  mem p := ∃ t, Uses u t ∧ t.eval v = p
  top := ⟨.top,trivial,rfl⟩
  bot := ⟨.bot,trivial,rfl⟩
  inf := by
    rintro _ _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨.inf p q,⟨hp,hq⟩,rfl⟩
  sup := by
    rintro _ _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨.sup p q,⟨hp,hq⟩,rfl⟩
  map f := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨.map f p,hp,rfl⟩
  pre f := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨.pre f p,hp,rfl⟩
  cyl Y := by
    rintro _ _ ⟨p,hp,rfl⟩
    exact ⟨.cyl Y p,hp,rfl⟩

theorem values_le (v : J → S.Emb T) (u : J → S.Sub) (U : T.Sub) :
    values v u ≤ U ↔ ∀ j, (v j).image (u j) ≤ U := by
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · apply Emb.image_le_iff.mpr
    exact fun _ p hp => h ⟨.input j p,hp,rfl⟩
  rintro X _ ⟨p,hp,rfl⟩
  induction p with
  | input j p => exact Emb.image_le_iff.mp (h j) hp
  | top => exact U.top
  | bot => exact U.bot
  | inf _ _ ih₁ ih₂ => exact U.inf (ih₁ hp.1) (ih₂ hp.2)
  | sup _ _ ih₁ ih₂ => exact U.sup (ih₁ hp.1) (ih₂ hp.2)
  | map _ _ ih => exact U.map _ (ih hp)
  | pre _ _ ih => exact U.pre _ (ih hp)
  | cyl _ _ ih => exact U.cyl _ (ih hp)

theorem values_eq (v : J → S.Emb T) (u : J → S.Sub) :
    values v u = ⨆ j, (v j).image (u j) :=
  eq_of_forall_ge_iff fun _ => (values_le ..).trans iSup_le_iff.symm

end Recipe

end OAI.NumberTheory.Langlands.WireSys
