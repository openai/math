module
public import OAI.NumberTheory.ShaFiniteness.Jets.MatrixKit
import OAI.NumberTheory.ShaFiniteness.Jets.Legs
import OAI.NumberTheory.ShaFiniteness.Jets.Finish
import OAI.NumberTheory.ShaFiniteness.Jets.Bridges

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits EC Filter

variable {E : Geo} {u : Param} {M : Type}

private theorem routes {D : ActData E u} {s : ℝ} (W : Workshop D s)
    (l : Layout u M) (S : Switch D.arena M) (c : Caliber E u) (h : Normal E u) :
    W.Routes (c.arch D.arena) l S where
  eligible σ := W.eligible l S (fun i => S.site_z i σ) σ _
  onPool σ := W.onPool l S (fun i => S.site_z i σ) σ
  clears := W.clears l S h
  idle := W.idle l S
  close σ P a hp := Workshop.close σ P a hp (fun i => W.step l S c i (hp i) (a i))
  endpoint := W.endpoint l S c

private theorem idle_switch {K : Amb} [NumberField K] [IsGalois ℚ K]
    (A : Arena E u K) (M : Type) : ∃ S : Switch A M, S.z = 0 :=
  ⟨{ β := 0
     β_bound := by simp
     z := 0
     z_mem := fun _ _ => zero_mem _
     z_height := fun i _ => by
       cases i <;> simp [Param.allowance] <;> money only
     b := A.b15
     b_mem := A.b15_mem
     b_tors := (reference A (dvd_refl _)).tors
     avoid := A.avoid_fifteen
     avoid_z := fun _ _ => by simpa using A.avoid_fifteen
     light := fun _ _ => by simp; money only
     follows := fun _ _ _ _ _ => .inl fun _ _ => rfl }, rfl⟩

/-- All the switch matrices and archimedean tests needed for activation. -/
public theorem nonempty_matrixKit (E : Geo) :
    ∀ᶠ u in large, ∀ D : ActData E u, Nonempty (MatrixKit D) := by
  have hn : ∀ᶠ u in large, Normal E u :=
    Param.tendsto_L.eventually (eventually_ge_atTop _)
  filter_upwards [Caliber.available E, hn] with u hc h D
  obtain ⟨c⟩ := hc
  exact ⟨c.arch D.arena, idle_switch D.arena,
    fun W _ l S => ⟨_, (routes W l S c h).specs⟩⟩

end OAI.NumberTheory.ShaFiniteness.Jets
