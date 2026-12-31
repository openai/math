module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Engine.Trip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Network

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise

variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
  {m : Machine U β σ μ h cost} {p : ℝ}


namespace Engine.Trip

variable {e : Engine m p} (w : e.Trip)

abbrev beacons := Incidence.lim w.spur m.b

def manifest : Flights w.view.obj where
  G j := w.climb (fun i => (m.f i).G j)
  H k := w.climb (fun i => (m.f i).H k)

lemma landed : Landed σ μ h w.view.c w.beacons :=
  w.dock.landed (q := m.q) m.witness
    (fun i => (m.S i).gr (m.b i).R)
    (fun j i => (m.S i).gr ((m.b i).P j))
    (fun k i => (m.S i).gr ((m.b i).J k))
    (fun j k i => (m.S i).gr ((m.b i).T j k)) m.landed

lemma massG (j) : rk (w.manifest.G j) = rk (w.beacons.P j) := by
  change _ = rk (w.spur fun i => (m.b i).P j)
  rw [w.spur_eq]
  exact w.rank_eq (fun i => (m.launch i).rkG j)

lemma massH (k) : rk (w.manifest.H k) = rk w.X + rk (w.beacons.J k) := by
  change _ = _ + rk (w.spur fun i => (m.b i).J k)
  rw [w.spur_eq,w.x_eq]
  exact w.rank_sum (fun i => (m.launch i).rkH k)

lemma network : Network w.view.c w.X w.Z w.beacons w.manifest := by
  have g j := w.no_loss (fun i => m.regG i j) (m.dG j)
  have k j := w.no_loss (fun i => m.regH i j) (m.dH j)
  exact {
    P _ := w.spur_le _
    R := w.spur_le _
    leG j := by
      change _ ≤ w.X ⊔ w.spur (fun i => (m.b i).P j)
      rw [w.X_sup]
      exact w.mono (fun i => (m.launch i).leG j)
    leH j := by
      change _ ≤ w.X ⊔ w.spur (fun i => (m.b i).R)
      rw [w.X_sup]
      exact w.mono (fun i => (m.launch i).leH j)
    le j := by
      change w.spur (fun i => (m.b i).J j) ≤ _
      rw [w.spur_eq]
      exact w.mono (fun i => ((m.launch i).infH j).ge.trans inf_le_left)
    regG j := (g j).1
    regH j := (k j).1
    rkG := w.massG
    rkH := w.massH
    dG j := (g j).2
    dH j := (k j).2
    circuit := by
      intro j k d
      refine ⟨w.climb (fun i => (m.f i).G j ⊔ (m.f i).H k),w.mono (fun _ => le_sup_left),
        w.mono (fun _ => le_sup_right),?_,?_⟩
      · change w.spur (fun i => (m.b i).T j k) ≤ _
        rw [w.spur_eq]
        exact w.mono (fun i => ((m.launch i).crossing d).ge.trans inf_le_right)
      · rw [add_assoc, ← w.massG, ← w.massH]
        exact w.rank_sum (fun i => rank_sep (disjoint_iff.mpr ((m.launch i).inter d)))
  }

end Engine.Trip
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
