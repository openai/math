module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Routes
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor.Whirls
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Mast.Rotor.Extraction

/-!
# Whirls at a displacement pulled back from the rig
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor

open MGL Gale Quake Tags.String Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {a : l.Rig} {z : S.Timbre p} {r : ℝ} {c : ℕ}

lemma whirl_at [Wall.MatchAPI] [ShuntingAPI] [EscapeAPI l]
    (hs : S.Strong p) (t : l.Nest) (op : (t.cue z).Open) (halo : t.Halo z)
    {Z : Finset ℕ} (w : Arrays S Z) {k : Z} (solo : ∀ i, i = k)
    (n : ℕ) {ε} (he : 0 < ε) :
    ∃ D, ∃ h : Nest.Ready (l:=l) { t with D := D }, Nest.Whirls _ h z w k n ε := by
  obtain ⟨q,_,_,_,reach,arr,lit⟩ := halo
  obtain ⟨D,fit,r,c,B,h⟩ := routes (a := arr.rig) (z := q.tag) op reach
  have hp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  refine ⟨D,fit, whirl hs Mast.Rotor.extraction { t with D := D } fit z w solo arr.rig (z₁ := q.tag) lit
    r B c (max 0 r) (pow_pos hp c) ?_ n he⟩
  intro T _
  obtain ⟨δ,h⟩ := h T
  refine ⟨δ,fun v hz => ?_⟩
  obtain ⟨z',o,tag,pump,bra,pose⟩ := h _ hz
  exact ⟨z',o,tag,pump,pose, fun _ hd s _ _ hx =>
    (bra s).synch ((le_max_left ..).trans hd) (hx.mono (air_le hd))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Rotor
