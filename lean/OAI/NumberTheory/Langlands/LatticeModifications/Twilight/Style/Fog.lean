module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style

/-!
# Simple spin at the limiting tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


namespace Style

lemma lit (s : Style S) (l : S.Scope p) :
    ((s.nest l).cue (s.fog p)).Lit s.J (Coil.beta p) :=
  ⟨⟨_,_,rfl,Tilt.norm_pFlat p⟩, fun _ => rfl, fun _ => rfl⟩

variable {s : Style S}

lemma Ready.halo (h : s.Ready l) : (s.nest l).Halo (s.fog p) := by
  obtain ⟨m,r⟩ := h.arranged
  exact ⟨_,false,m,_,.refl .., r _, s.lit l⟩

lemma Ready.shines (h : s.Ready l) : (s.nest l).Shines (s.fog p) := by
  obtain ⟨m,r⟩ := h.arranged
  let g : l.Rig := ⟨s.a,false,s.J,m,r⟩
  have fixed (z : S.Timbre p) : turned 0 z = z := by
    funext i; cases i <;> simp [turned]
  have step (z : S.Timbre p) :
      ∃ e : ((s.nest l).cue z).String false ≃ g.String (turned 0 z),
        Scope.Quake.Spin 0 e ∧ ∀ B d, e (((s.nest l).pose h.nest z B d).string false)
          = g.cm B (turned 0 z) := by
    rw [fixed]
    exact ⟨_,.nil ..,fun _ _ => rfl⟩
  choose e spin cm using step
  refine ⟨⟨h.nest,g,0,0,e,spin,cm⟩, Coil.beta p, ?_⟩
  change (g.cue (turned 0 (s.fog p))).Lit s.J _
  rw [fixed]
  exact s.lit l

end Style

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
