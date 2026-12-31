module

public import OAI.NumberTheory.Langlands.LatticeModifications.Match
public import OAI.AlgebraicGeometry.Langlands.Ban

/-!
# Integral meromorphic families
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime] {E K A : Type}
  [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  [CharP K p] [PerfectRing K p]
  [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A] [Nontrivial A]

variable (p) in
abbrev merEval (z : A →ₐ[K] K) :=
  MF.map p (Ban.eval z).toRingHom (Ban.norm_eval_le z)

lemma norm_le_of_merEval {x : MF p (Ban K A)} {b : ℝ}
    (h : ∀ z, ‖merEval p z x‖ ≤ b) : ‖x‖ ≤ b := by
  refine MF.norm_le_of_map (fun z => (Ban.eval z).toRingHom)
    (fun z => Ban.norm_eval_le z) ?_ x b h
  intro y c hc
  obtain ⟨z⟩ : Nonempty (A →ₐ[K] K) := by
    by_contra he
    have : ‖(1 : Ban K A)‖ ≤ 0 := (Ban.norm_le_iff le_rfl).mpr (fun z => (he ⟨z⟩).elim)
    rw [norm_one] at this
    exact zero_lt_one.not_ge this
  exact (Ban.norm_le_iff ((norm_nonneg _).trans (hc z))).mpr hc

variable (p) in
abbrev terminalEval (z : A →ₐ[K] K) :
    Frame p (Ban K A) →+* Frame p K :=
  Frame.map (unitBall.map (Ban.eval z).toRingHom (Ban.norm_eval_le z))
    (.of_le (fun _ => Ban.norm_eval_le z _))

namespace Gauge

lemma pole_of_merEval {x : Gauge n E (MF p (Ban K A))} {b : ℝ}
    (h : ∀ z, Pole (map (merEval p z) x) b) : x.Pole b := by
  constructor
  · exact fun _ _ _ => norm_le_of_merEval fun z => (h z).1 ..
  · intro e i j
    refine norm_le_of_merEval fun z => ?_
    have hx := (h z).2
    rw [← map_inv] at hx
    exact hx ..

lemma terminal_of_merEval {f : (A →ₐ[K] K) → Gauge n E (Frame p K)}
    (h : ∃ x : Gauge n E (MF p (Ban K A)),
      ∀ z, map (merEval p z) x = map MF.of (f z)) :
    ∃ x : Gauge n E (Frame p (Ban K A)), ∀ z, map (terminalEval p z) x = f z := by
  obtain ⟨x,hx⟩ := h
  have hp : x.Pole 0 := pole_of_merEval (fun z => by rw [hx]; exact pole_mf_of _)
  obtain ⟨g,rfl⟩ := (mf_pole_zero_iff _).mp hp
  exact ⟨g, fun z => map_injective MF.of_injective (by
    rw [← hx]
    ext
    exact (MF.map_of ..).symm)⟩

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
