module

public import OAI.NumberTheory.Langlands.WireSys.GenerateAttain

/-!
# Common core (same theory of the wires)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {R S T : WireSys C}

/-- Two systems have a common core if some system embeds into both. -/
def Common (S T : WireSys C) : Prop :=
  ∃ R : WireSys C, Nonempty (R.Emb S) ∧ Nonempty (R.Emb T)

theorem Emb.common (f : S.Emb T) : S.Common T :=
  ⟨S, ⟨.id S⟩, ⟨f⟩⟩

namespace Common

@[refl] theorem refl (S : WireSys C) : S.Common S :=
  (Emb.id S).common

@[symm] theorem symm (h : S.Common T) : T.Common S := by
  obtain ⟨_, f, g⟩ := h
  exact ⟨_, g, f⟩

theorem nonempty (h : S.Common T) : Nonempty ((⊥ : S.Sub).sys.Emb T) := by
  obtain ⟨_, ⟨f⟩, ⟨g⟩⟩ := h
  exact ⟨g.comp ((⊥ : S.Sub).incl.liftThrough f (by rw [Emb.range_incl]; exact bot_le))⟩

theorem trans (h : R.Common S) (k : S.Common T) : R.Common T :=
  ⟨_, h.symm.nonempty, k.nonempty⟩

theorem mass_eq (h : S.Common T) (X : C) : S.mass X = T.mass X := by
  obtain ⟨_, ⟨f⟩, ⟨g⟩⟩ := h
  rw [← f.mass_eq, g.mass_eq]


/-- Extension including empty family. -/
theorem extend_attain {ι : Type*} {Q : ι → WireSys C} {f : ∀ i, (Q i).Emb S}
    {g : ∀ i, (Q i).Emb T} [T.Attained] (h : S.Common T) (j : Emb.Joint f g)
    (hf : (⨆ i, (f i).range).attain = ⊤) :
    ∃! e : S.Emb T, ∀ i, e.comp (f i) = g i := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · obtain ⟨g₀⟩ := h.nonempty
    obtain ⟨e, -, -⟩ := Emb.extend_attain (e := (⊥ : S.Sub).incl) (by
      rw [Emb.range_incl]; simpa only [iSup_of_empty] using hf) g₀
    exact ⟨e, isEmptyElim, fun _ _ => Emb.ext_of_generate hf isEmptyElim⟩
  · exact j.extend_attain hf

end Common
end OAI.NumberTheory.Langlands.WireSys
