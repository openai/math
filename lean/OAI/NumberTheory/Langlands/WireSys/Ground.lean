module

public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# The ground cuts lie in any subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {S : WireSys C} {X : C}

theorem ground_repr (p : Sb X) : (ofCategory C).map p.incl ⊤ = p :=
  (Mor.push_top _).trans (Sb.range_incl _)

namespace Emb

theorem onto_ground (e : S.Emb (ofCategory C)) : e.Surjective := by
  intro X p
  change Sb X at p
  exact ⟨S.map p.incl ⊤, by rw [RawPP.Hom.app_map, RawPP.Hom.app_top, ground_repr]⟩

theorem ground_app (e : (ofCategory C).Emb S) (p : Sb X) :
    e p = S.map p.incl ⊤ := by
  rw [← e.app_top, ← RawPP.Hom.app_map, ground_repr]

theorem range_ground (e : (ofCategory C).Emb S) : e.range = ⊥ :=
  bot_unique (range_le_iff.mpr fun p => by
    rw [ground_app]
    exact (⊥ : S.Sub).map _ (⊥ : S.Sub).top)

end Emb

end OAI.NumberTheory.Langlands.WireSys
