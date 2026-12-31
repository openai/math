module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor.WhirlAt
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest.Adjust
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tier

/-!
# Changing a whirl's displacement
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL Gale Quake Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {a : l.Rig} {z : S.Timbre p} {r : ℝ} {c : ℕ}

attribute [local instance] diagLaw

private lemma relabel_eq (j : l.J) (e : AutoSpace S.n F) :
    Nest.relabel j⁻¹ e = l.view e (1,j,1) := by
  let := l.action
  change MulOpposite.op j⁻¹⁻¹ • e =
    (1 : MGL S.n (Adele F))⁻¹ • (MulOpposite.op j • ((Offset.adel 1)⁻¹ • e))
  simp

private lemma bounded [HaveLocale] (j : l.J) : Nest.Bounded j⁻¹ := by
  intro n
  obtain ⟨m,h⟩ := Rig.tier_mark n (K := {j}) isCompact_singleton
  obtain ⟨k,g⟩ := Rig.tier_shift l n (K := {j⁻¹}) isCompact_singleton
  refine ⟨max m k, fun e he => ?_, fun hx => ?_⟩
  · rw [relabel_eq]
    exact S.levels.subset (le_max_left ..) (h e he j rfl)
  · exact (g j⁻¹ rfl hx).weaken (by exact_mod_cast le_max_right m k)

lemma Rig.Rotor.whirling [Wall.MatchAPI] [ShuntingAPI] [EscapeAPI l] [HaveLocale]
    (hs : S.Strong p) (pin : l.Pins) : l.Whirling := by
  intro Z t h z op halo w k solo n ε he
  obtain ⟨D,fit,wh⟩ := whirl_at hs t op halo w solo n he.1
  have fit : l.Fits t.shape t.c D := fit
  have inv : Tori.shift l.perm (t.D - D) = t.D - D := by
    rw [map_sub, h.degree, fit.degree]
    abel
  obtain ⟨j,_,hj⟩ := pin _ inv
  refine Nest.adjust j⁻¹ (bounded j) (fun z aux e s => ?_) wh
  have a := ((t.cue z).isPose fit aux e).mark fit.degree inv hj
  rw [show D + (t.D - D) = t.D by abel] at a
  rw [relabel_eq]
  have eq := ((t.cue z).isPose h aux _).unique a
  exact congrArg (fun x => x.string s) eq

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
