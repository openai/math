module

public import OAI.NumberTheory.Transcendence.Arcs.OrbitSpace
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-! # Metric on an isometric-action orbit space

Distance is the infimum over pairs of representatives. It gives the quotient topology,
and is positive definite if that space is T₀.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.OrbitSpace

open Function Set Topology

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

section pseudo

variable [PseudoMetricSpace X]

instance [IsIsometricSMul Γ X] : Dist (OrbitSpace Γ X) where
  dist p q := sInf {r | ∃ x, mk Γ x = p ∧ ∃ y, mk Γ y = q ∧ dist x y = r}

variable [IsIsometricSMul Γ X]

lemma le_dist_iff {c : ℝ} {p q : OrbitSpace Γ X} :
    c ≤ dist p q ↔ ∀ x, mk Γ x = p → ∀ y, mk Γ y = q → c ≤ dist x y := by
  obtain ⟨x, rfl⟩ := surjective_mk p
  obtain ⟨y, rfl⟩ := surjective_mk q
  change c ≤ sInf _ ↔ _
  rw [le_csInf_iff]
  · constructor
    · intro h x hx y hy
      exact h _ ⟨x,hx,y,hy,rfl⟩
    · rintro h _ ⟨x,hx,y,hy,rfl⟩
      exact h x hx y hy
  · exact ⟨0, by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩
  · exact ⟨_, x, rfl, y, rfl, rfl⟩

variable (Γ) in
lemma dist_mk_le (x y : X) : dist (mk Γ x) (mk Γ y) ≤ dist x y :=
  le_dist_iff.mp le_rfl x rfl y rfl

lemma le_dist_mk_iff {c : ℝ} {x : X} {q : OrbitSpace Γ X} :
    c ≤ dist (mk Γ x) q ↔ ∀ y, mk Γ y = q → c ≤ dist x y := by
  rw [le_dist_iff]
  refine ⟨fun h => h x rfl, ?_⟩
  rintro h x' hx' y hy
  obtain ⟨γ, hγ⟩ := mk_eq_mk.mp hx'
  rw [← dist_smul γ, hγ]
  exact h _ ((mk_smul γ _).trans hy)

lemma dist_mk_lt_iff {c : ℝ} {x : X} {q : OrbitSpace Γ X} :
    dist (mk Γ x) q < c ↔ ∃ y, mk Γ y = q ∧ dist x y < c := by
  rw [← not_le, le_dist_mk_iff]
  simp

instance : PseudoMetricSpace (OrbitSpace Γ X) := by
  refine .ofDistTopology dist ?_ ?_ ?_ ?_
  · intro p
    obtain ⟨x,rfl⟩ := surjective_mk p
    apply le_antisymm ((dist_mk_le Γ x x).trans_eq (dist_self _))
    exact le_dist_iff.mpr fun _ _ _ _ => dist_nonneg
  · have symm (p q : OrbitSpace Γ X) : dist p q ≤ dist q p := by
      rw [le_dist_iff]
      rintro y rfl x rfl
      exact (dist_mk_le Γ x y).trans_eq (dist_comm ..)
    exact fun _ _ => le_antisymm (symm ..) (symm ..)
  · intro p q r
    obtain ⟨x,rfl⟩ := surjective_mk p
    rw [← sub_le_iff_le_add, le_dist_mk_iff]
    rintro y rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_dist_mk_iff]
    rintro z rfl
    rw [sub_le_iff_le_add']
    exact (dist_mk_le Γ x z).trans (dist_triangle x y z)
  · intro s
    rw [← isQuotientMap_mk.isOpen_preimage, Metric.isOpen_iff]
    constructor
    · intro h p hp
      obtain ⟨x,rfl⟩ := surjective_mk p
      obtain ⟨ε,hε,hball⟩ := h x hp
      refine ⟨ε,hε,?_⟩
      intro q hq
      obtain ⟨y,rfl,h⟩ := dist_mk_lt_iff.mp hq
      exact hball (Metric.mem_ball'.mpr h)
    · intro h x hx
      obtain ⟨ε,hε,hball⟩ := h (mk Γ x) hx
      exact ⟨ε,hε,fun y hy =>
        hball _ ((dist_mk_le Γ x y).trans_lt (Metric.mem_ball'.mp hy))⟩

lemma lipschitzWith_mk : LipschitzWith 1 (mk Γ : X → _) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_mk_le Γ x y

lemma lipschitzWith_iff {Y : Type*} [PseudoMetricSpace Y] {f : OrbitSpace Γ X → Y}
    {K : NNReal} : LipschitzWith K f ↔ LipschitzWith K (f ∘ mk Γ) := by
  refine ⟨fun h => by simpa using h.comp lipschitzWith_mk, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul, lipschitzWith_iff_dist_le_mul]
  simp only [comp_apply]
  intro h p q
  rcases K.coe_nonneg.eq_or_lt with hK | hK
  · rw [← hK, zero_mul]
    obtain ⟨x,rfl⟩ := surjective_mk p
    obtain ⟨y,rfl⟩ := surjective_mk q
    simpa only [← hK, zero_mul] using h x y
  rw [← div_le_iff₀' hK, le_dist_iff]
  rintro x rfl y rfl
  exact (div_le_iff₀' hK).mpr (h x y)

end pseudo

instance [MetricSpace X] [IsIsometricSMul Γ X] [LocallyCompactSpace X]
    [ProperlyDiscontinuousSMul Γ X] :
    MetricSpace (OrbitSpace Γ X) := .ofT0PseudoMetricSpace _

end OAI.NumberTheory.Transcendence.Arcs.OrbitSpace
