module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Quarters
public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue

/-!
Activation lemma for `Bazaar`, from census, reservoir and their flow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open KH Wall MGL FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {r : Reservoir} {c : Census} [HaveLocale]

lemma coinAmount (l : S.Scope p) (t : S.FanMap) :
    l.trace Unit (LocallyConstant.charFn ℝ (t.clopen_coin l)) = t.mass := by
  let := (l.setting Unit).action
  refine (l.trace_amount Unit _ (t.large_panel _) _ ?_).trans (t.coin_mass _)
  intro d
  rw [← t.diagram_preimage_coin l]
  rfl

variable [Bunker.EstateAPI l.ground]
  {g : Rise l Unit} {L : Lounge g} {Y : Set (Root g)}

lemma shows {D : Diadem g} {k : Crown D} {t σ}
    (f : FlowsInto r c)
    (st : L.Stocked r Y) (cut : Cutglass D) (ok : c.accept k)
    (al : L.Aligned t σ) (d) :
    (L.district d Y t).Shows (c.emblem l) (L.gallery k t σ) :=
  st.shows cut ok d al ⟨t.clopen_coin _,t.fixed_coin _⟩ (t.represents_coin _) (f.accept ok)
    (coinAmount l t)

variable [HaveBridge]

theorem bazaar (f : FlowsInto r c) (b : c.Basic) :
    Bazaar l r c where
  basic := b
  portrait := l.portrait _
  shows := shows f
  sound {g L _} st d t := by
    refine ⟨st.ordinary,L.rate_pos _ _,?_,st.admits.coffer t,?_⟩
    · intro K k
      exact (L.rate_radius st.ordinary st.weave.pos d st.finite k).1
    · obtain ⟨σ,al⟩ := st.ready t
      obtain ⟨n,_,k,ok⟩ := crown_polar b st.ordinary 0
      exact ⟨_,_,shows f st (cutglass_polar (l.portrait _) n) ok al d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
