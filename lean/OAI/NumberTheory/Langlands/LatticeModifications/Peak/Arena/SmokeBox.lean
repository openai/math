module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Solar
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Hearth

/-!
# Sky diagonal over clear or bright charges

P4 `peak:tester`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

def Permit (v : Arena S B) : Bool → Qty → v.Sky → Prop
  | true => v.bright
  | false => v.clear

variable (v)

/-- Diagonalize an annual cost-to-zero test with the clear or bright guard. Takes
Sky-aperture hypothesis. Gives Sway-aperture conclusion. Use when the raw test, without the
guard, is entirely layer-local. -/
lemma cheap {X : Type} (g : v.m.Good) (bright : Bool)
    (A : Qty → v.m.Q.Yaw → Turret.Assay v.turret I X)
    (h : ∀ᶠ k in atTop, ∀ x b, v.F.White x → v.Permit bright x b →
      (A x b.2).Cheap v.wheel.U (fun _ => k) b.1) :
    ∀ᶠ k in v.turret.slow, ∀ x (a : v.Yaw), v.F.White x → v.Permit bright x (v.horizon a) →
      (A x a.2).Cheap v.wheel.U k a.1.drift := by
  have main : ∀ᶠ k in v.turret.slow, ∀ (x : {x // v.F.White x}) (f : v.m.Q.Yaw) (j : ℚ),
      (∃ a : v.turret.Aperture, Drift.limitHom _ a = (j:ℝ) ∧ v.Permit bright x.1 (a,f)) →
      ∀ a : v.turret.Aperture, Drift.limitHom _ a = (j:ℝ) → (A x.1 f).Cheap v.wheel.U k a := by
    apply eventually_countable_forall.mpr
    intro x
    apply eventually_countable_forall.mpr
    intro f
    apply eventually_countable_forall.mpr
    intro j
    rw [eventually_imp_distrib_left]
    rintro ⟨a,e,p⟩
    apply Turret.Assay.cheap
    have z : ∃ K ∈ 𝓝 (Drift.limitHom _ a), ∀ c : v.turret.Aperture, Drift.limitHom _ c ∈ K →
        v.Permit bright x.1 (c,f) := by
      cases bright
      · exact clear.localize (b := (a,f)) p g
      · exact Arena.bright.localize (b := (a,f)) p g
    obtain ⟨K,kn,hk⟩ := z
    exact ⟨K,e ▸ kn,h.mono fun _ t c r => t x.1 (c,f) x.2 (hk _ r)⟩
  exact main.mono fun _ t x a w p => t ⟨x,w⟩ _ _ ⟨_, Sway.limit_drift a.1,p⟩ _ (Sway.limit_drift a.1)

end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
