module

public import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.Param.Factors
import OAI.NumberTheory.Langlands.ParamRoots

/-! Decompose by rates, retaining the top rate (P6 ex:pole). -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open HasTime

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]

/-- `TopRate d P U`: real rates ≤ d, and U the (normalized) part of rate d. -/
inductive TopRate (d : ℝ) : Param G → Param G → Prop
  | of (a : ℝ) (P : Param G) (h : a ≤ d) (u : P.Unitary) :
    TopRate d (P.twist a) (if a = d then P else 0)
  | add {P Q U V} : TopRate d P U → TopRate d Q V → TopRate d (P + Q) (U + V)

variable {P U : Param G} {d : ℝ}

lemma TopRate.raise (h : TopRate d P U) {e} (he : d < e) : TopRate e P 0 := by
  induction h with
  | of a P ha u =>
    simpa [(ha.trans_lt he).ne] using TopRate.of a P (ha.trans he.le) u
  | add _ _ ih jh => simpa using ih.add jh

lemma topRate_of_unitary (h : P.Unitary) : TopRate 0 P P := by
  simpa using TopRate.of 0 P (le_refl _) h

lemma TopRate.norm (h : TopRate 0 P U) {g : G} (hg : 0 ≤ time g) :
    ∀ z ∈ P.roots g, ‖z‖ ≤ 1 := by
  induction h with
  | of a P ha u =>
    intro z hz
    rw [u.norm_root_twist _ hz, Complex.ofReal_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ha hg
  | add _ _ ih jh =>
    intro z
    rw [Param.roots_add, Multiset.mem_add]
    exact fun hz ↦ hz.elim (ih z) (jh z)

lemma exists_topRate (P : Param G) :
    ∃ d U, TopRate d P U ∧ 0 ≤ d ∧ (0 < d → U ≠ 0) := by
  induction P using Param.simple_induction with
  | zero => exact ⟨0, _, topRate_of_unitary Param.unitary_zero, le_rfl, by simp⟩
  | simple Q h =>
    obtain ⟨U,a,s,u,rfl⟩ := h.exists_unitary
    rcases le_total a 0 with ha|ha
    · exact ⟨0, _, TopRate.of a U ha u, le_rfl, by simp⟩
    · exact ⟨a, _, TopRate.of a U le_rfl u, ha, fun _ ↦ by simp [s.ne_zero]⟩
  | add A B ih jh =>
    obtain ⟨d,U,h,hd,hu⟩ := ih
    obtain ⟨e,V,k,he,hv⟩ := jh
    rcases lt_trichotomy d e with lt|rfl|gt
    · exact ⟨e,V, by simpa using (h.raise lt).add k, he, hv⟩
    · exact ⟨d,U + V, h.add k, hd, fun pos ↦ by simp [hu pos]⟩
    · exact ⟨d,U, by simpa using h.add (k.raise gt), hd, hu⟩

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
