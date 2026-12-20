module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Harvest
public import OAI.NumberTheory.RankCircuits.WAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum
open scoped NumberField

variable {S : Scene} {K α β : Type} [Field K] [NumberField K] {P : Setup K S}
  {x : Desk P α} {y : Desk P β} [WAPI]

section
variable [IsGalois ℚ K] {f : α → 𝓞 K} {g : β → 𝓞 K}

lemma Tag.carry {b : Band} (h : x.Tag b f) (hc : x.Carries f y g) : y.Tag b g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

lemma Tagged.carry {e : Entry K} (h : x.Tagged e f) (hc : x.Carries f y g) : y.Tagged e g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

end

lemma SubTagged.carry {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {ι : L →+* K} {e : Entry L} {f : α → 𝓞 L} {g : β → 𝓞 L}
    (h : x.SubTagged ι e f) (hc : x.Carries f y g) : y.SubTagged ι e g :=
  fun v F j hj => World.TagRules.carries_tag (hc v) (F.slab_cell j)
    ⟨j.a, j.b, subset_rfl⟩ (h v F j hj)

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
