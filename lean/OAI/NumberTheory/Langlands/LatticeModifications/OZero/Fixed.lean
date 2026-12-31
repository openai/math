module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Fixed-terrain reference
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {t v : Terrain l y} {z : I → Badge → ℕ} {A : Badges}

lemma fixed_valid (h : (Terrain.land (fun _ => t) v z).Valid U A) :
    (Terrain.land (fun _ => t) t z).Valid U A := by
  have qu s (hs : s ∈ A.slots) : t.venue.quake s = v.venue.quake s := by
    suffices t.venue.tag s = v.venue.tag s by unfold Venue.quake; rw [this]
    funext i
    apply Tag.ext
    apply sub_eq_zero.mp
    apply Witt.bracket_sep
    intro a
    obtain ⟨_,hm⟩ := (h.v s hs i (a * Real.log p)).exists
    have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
    rw [Tags.integralDepth, mul_div_cancel_right₀ _ hp.ne'] at hm
    exact hm
  constructor
  · intro s hs
    change (t.venue.quake s).Legal
    rw [qu s hs]
    exact h.legal s hs
  · intro s hs
    change (t.venue.quake s).Standard
    rw [qu s hs]
    exact h.standard s hs
  · intro s _ i d
    exact Eventually.of_forall fun _ => by
      change (t.venue.tag s i).α - (t.venue.tag s i).α ∈ _
      rw [sub_self]; exact zero_mem _
  · change Schedule.Strict t.sched p _ A
    intro b hb
    have side : t.sched.side b.col = v.sched.side b.col := (h.s.side b hb).exists.choose_spec
    have color : t.sched.color b.col = v.sched.color b.col :=
      tendsto_nhds_unique tendsto_const_nhds (h.s.color b hb)
    rw [side,color]
    exact h.strict b hb
  · exact ⟨fun _ _ => Eventually.of_forall fun _ => rfl,
      fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds,
      fun _ _ => tendsto_const_nhds⟩
  · exact h.flight

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
