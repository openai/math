module

public import OAI.NumberTheory.HeckeWeil.AR.Register
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Pull

/-!
# Conditional completeness of lattice windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR
namespace Tower.Lat

variable {H : Stage} {M : H.Motion} {T : Tower M} [H.Full]
variable {L K : T.Lat}

theorem Stable.iSup {ι : Sort*} {U : ι → (L.window K).Cut}
    (h : ∀ i, Stable (U i)) : Stable (⨆ i, U i) := by
  intro s hs
  let f := shiftWin s (L.down_le hs) (K.down_le hs)
  have hf : M.Semi s (L.window K) (L.window K) f := semi_shiftWin ..
  let pre : (L.window K).IsCut (fun x ↦ f x ∈ ⨆ i, U i) :=
    Motion.twist_cut.mp ((⨆ i, U i).isCut.comp (Motion.as_src.mp hf))
  change (⨆ i, U i) ≤ pre.cut
  refine iSup_le fun i x hx ↦ ?_
  exact Cut.mem_of_le (le_iSup U i) (h i hs hx)

theorem exists_lub (s : Set T.Lat) (hb : BddAbove s) (hn : s.Nonempty) :
    ∃ P, IsLUB s P := by
  obtain ⟨L, hL⟩ := hb
  obtain ⟨K, hK⟩ := hn
  have h := Stable.iSup (fun P : s ↦ P.val.stable_cut L K)
  refine ⟨h.pull, ?_, ?_⟩
  · intro P hP
    rw [← cut_le_cut_iff (hL hP) (h.le_pull (hL hK)), Stable.cut_pull]
    exact le_iSup (fun Q : s ↦ Q.val.cut L K) ⟨P, hP⟩
  · intro P hP
    rw [← cut_le_cut_iff h.pull_le (hP hK), Stable.cut_pull]
    exact iSup_le fun Q ↦ cut_mono (hP Q.property) L K

instance : ConditionallyCompleteLattice T.Lat :=
  letI : Nonempty T.Lat := ⟨0⟩
  letI : SupSet T.Lat := ⟨fun s ↦ Classical.epsilon (IsLUB s)⟩
  conditionallyCompleteLatticeOfLatticeOfsSup _ fun s hb hn ↦
    Classical.epsilon_spec (exists_lub s hb hn)

instance : WindowLat T.Lat where
  strict := inferInstance
  capped := capped

end OAI.NumberTheory.ShaFiniteness.Tower.Lat
