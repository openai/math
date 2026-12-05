module
public import OAI.Yamabe.Monopole.ConfigurationSpin
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Manifolds.Bundle.Curvature

namespace OAI

/-! # Connections and covering projections

Each projection here is identity on Lie algebras. Therefore downstairs
connections can be used literally as upstairs connections, and vice versa.

Proofs repeat the same short argument for each projection to keep statements
free of type casts.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} {s : Set X} {x : X}

section

variable {P Q : Bundle X Spin4} {u : X → Spin4} {A : Connection X Spin4}

theorem pushConn_spinRot (A : Connection X Spin4) : Connection.push Spin4.rot A = A := by
  unfold Connection.push
  simp only [Spin4.dLie_rot]
  rfl

@[aos]
theorem smoothConnectionWithin_spinRot [RegularModel X 1] (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.spinRot.SmoothConnectionWithin n A s x ↔ P.SmoothConnectionWithin n A s x := by
  simpa only [pushConn_spinRot, spinRot] using smoothConnectionWithin_push_iff (n := n) (A := A) Spin4.rot
    (by rw [Spin4.dLie_rot]; exact ⟨.id ℝ _, fun _ => rfl⟩) hx hs hP

theorem gaugeWithin_spinRot [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : P.SmoothBundleMapWithin Q 1 u s x)
    (A : Connection X Spin4) :
    P.spinRot.gaugeWithin Q.spinRot (Spin4.rot ∘ u) A s x = P.gaugeWithin Q u A s x := by
  simpa only [pushConn_spinRot, spinRot] using gaugeWithin_push Spin4.rot hx hs hu A

theorem curvatureWithin_spinRot [RegularModel X 2] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    P.spinRot.curvatureWithin A s x = P.curvatureWithin A s x := by
  have h := curvatureWithin_push Spin4.rot hx hs hP hA
  rw [pushConn_spinRot, Spin4.dLie_rot] at h
  exact h

end

section

variable {P Q : Bundle X CoveringGaugeGroup} {u : X → CoveringGaugeGroup} {A : Connection X CoveringGaugeGroup}

theorem pushConn_gauProj (A : Connection X CoveringGaugeGroup) :
    Connection.push GaugeGroup.proj A = A := by
  unfold Connection.push
  simp only [GaugeGroup.dLie_proj]
  rfl

@[aos]
theorem smoothConnectionWithin_gauProj [RegularModel X 1] (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push GaugeGroup.proj).SmoothConnectionWithin n A s x ↔ P.SmoothConnectionWithin n A s x := by
  simpa only [pushConn_gauProj] using smoothConnectionWithin_push_iff (n := n) (A := A) GaugeGroup.proj
    (by rw [GaugeGroup.dLie_proj]; exact ⟨.id ℝ _, fun _ => rfl⟩) hx hs hP

theorem gaugeWithin_gauProj [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : P.SmoothBundleMapWithin Q 1 u s x)
    (A : Connection X CoveringGaugeGroup) :
    (P.push GaugeGroup.proj).gaugeWithin (Q.push GaugeGroup.proj) (GaugeGroup.proj ∘ u) A s x = P.gaugeWithin Q u A s x := by
  simpa only [pushConn_gauProj] using gaugeWithin_push GaugeGroup.proj hx hs hu A

theorem curvatureWithin_gauProj [RegularModel X 2] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    (P.push GaugeGroup.proj).curvatureWithin A s x = P.curvatureWithin A s x := by
  have h := curvatureWithin_push GaugeGroup.proj hx hs hP hA
  rw [pushConn_gauProj, GaugeGroup.dLie_proj] at h
  exact h

end

section

variable {P Q : Bundle X GaugeGroup} {u : X → GaugeGroup} {A : Connection X GaugeGroup}

theorem pushConn_gauAdjProj (A : Connection X GaugeGroup) :
    Connection.push AdjointGaugeGroup.proj A = A := by
  unfold Connection.push
  simp only [AdjointGaugeGroup.dLie_proj]
  rfl

@[aos]
theorem smoothConnectionWithin_gauAdjProj [RegularModel X 1] (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push AdjointGaugeGroup.proj).SmoothConnectionWithin n A s x ↔ P.SmoothConnectionWithin n A s x := by
  simpa only [pushConn_gauAdjProj] using smoothConnectionWithin_push_iff (n := n) (A := A) AdjointGaugeGroup.proj
    (by rw [AdjointGaugeGroup.dLie_proj]; exact ⟨.id ℝ _, fun _ => rfl⟩) hx hs hP

theorem gaugeWithin_gauAdjProj [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : P.SmoothBundleMapWithin Q 1 u s x)
    (A : Connection X GaugeGroup) :
    (P.push AdjointGaugeGroup.proj).gaugeWithin (Q.push AdjointGaugeGroup.proj) (AdjointGaugeGroup.proj ∘ u) A s x = P.gaugeWithin Q u A s x := by
  simpa only [pushConn_gauAdjProj] using gaugeWithin_push AdjointGaugeGroup.proj hx hs hu A

theorem curvatureWithin_gauAdjProj [RegularModel X 2] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    (P.push AdjointGaugeGroup.proj).curvatureWithin A s x = P.curvatureWithin A s x := by
  have h := curvatureWithin_push AdjointGaugeGroup.proj hx hs hP hA
  rw [pushConn_gauAdjProj, AdjointGaugeGroup.dLie_proj] at h
  exact h

end

section

variable {P Q : Bundle X (Spin4 × GaugeGroup)} {u : X → (Spin4 × GaugeGroup)} {A : Connection X (Spin4 × GaugeGroup)}

theorem pushConn_combProj (A : Connection X (Spin4 × GaugeGroup)) :
    Connection.push SpinGaugeGroup.proj A = A := by
  unfold Connection.push
  simp only [SpinGaugeGroup.dLie_proj]
  rfl

@[aos]
theorem smoothConnectionWithin_combProj [RegularModel X 1] (hx : x ∈ s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    (P.push SpinGaugeGroup.proj).SmoothConnectionWithin n A s x ↔ P.SmoothConnectionWithin n A s x := by
  simpa only [pushConn_combProj] using smoothConnectionWithin_push_iff (n := n) (A := A) SpinGaugeGroup.proj
    (by rw [SpinGaugeGroup.dLie_proj]; exact ⟨.id ℝ _, fun _ => rfl⟩) hx hs hP

theorem gaugeWithin_combProj [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : P.SmoothBundleMapWithin Q 1 u s x)
    (A : Connection X (Spin4 × GaugeGroup)) :
    (P.push SpinGaugeGroup.proj).gaugeWithin (Q.push SpinGaugeGroup.proj) (SpinGaugeGroup.proj ∘ u) A s x = P.gaugeWithin Q u A s x := by
  simpa only [pushConn_combProj] using gaugeWithin_push SpinGaugeGroup.proj hx hs hu A

theorem curvatureWithin_combProj [RegularModel X 2] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 2 s x) (hA : P.SmoothConnectionWithin 1 A s x) :
    (P.push SpinGaugeGroup.proj).curvatureWithin A s x = P.curvatureWithin A s x := by
  have h := curvatureWithin_push SpinGaugeGroup.proj hx hs hP hA
  rw [pushConn_combProj, SpinGaugeGroup.dLie_proj] at h
  exact h

end

end Yamabe.Manifolds.Bundle

end

end OAI
