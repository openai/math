module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Witt
import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Silt
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import Mathlib.RingTheory.Henselian

/-!
# Agreement as intersection over smaller depths

For dictionary correspondence at depths outside the value group.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coset

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt
variable {n p : ℕ} {E K : Type} [Fact p.Prime]
  [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]
  {s t : ℝ}

local notation "R" => Frame p K
local notation "A" => WittVector p (unitBall K)
local notation "I" => Tags.depth p K
local notation "ι" => algebraMap A R

private lemma lp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

private lemma deep_of_lt {T : Type} [Norm T] {x : T} (hs : 0 < s)
    (h : ∀ t : ℝ, 0 < t → t < s → Deep p x (t / Real.log p)) :
    Deep p x (s / Real.log p) := by
  unfold Deep
  by_contra! hx
  obtain ⟨a, ha⟩ := exists_pRad_eq p ((pRad_pos p _).trans hx)
  rw [← ha, pRad_lt_pRad, lt_div_iff₀ (lp p)] at hx
  obtain ⟨t, ht, hts⟩ := exists_between (max_lt hx hs)
  obtain ⟨ha', ht'⟩ := max_lt_iff.mp ht
  rw [← lt_div_iff₀ (lp p)] at ha'
  exact ha'.not_ge (pRad_le_pRad.mp (ha.trans_le (h t ht' hts)))


private lemma anti (le : t ≤ s) : I s ≤ I t :=
  Frame.ideal_anti (div_le_div_of_nonneg_right le (lp p).le)

private lemma int_of_lt (hs : 0 < s) (x : R)
    (h : ∀ t, 0 < t → t < s → ∃ a : A, x - ι a ∈ I t) :
    ∃ a : A, x - ι a ∈ I s := by
  obtain ⟨z, hz⟩ := Frame.approx x (s / Real.log p)
  have crit {t} (le : t ≤ s) :
      (∃ a : A, x - ι a ∈ I t) ↔ ∀ i < 0, Deep p (z.digit i) (t / Real.log p) := by
    rw [← Laurent.exists_integral_mod]
    refine exists_congr fun a => ?_
    rw [Frame.algebraMap_eq, ← Frame.of_mem_ideal, map_sub,
      Frame.sub_mem_ideal, Frame.sub_mem_ideal,
      Frame.sub_mem_ideal.mp (anti le hz)]
  exact (crit le_rfl).mpr fun i hi =>
    deep_of_lt hs fun t ht lt => (crit lt.le).mp (h t ht lt) i hi

variable [CompleteSpace K]

private lemma loc (hs : 0 < s) : IsLocalHom (sand A (I s)) := by
  apply isLocalHom_of_le_jacobson_bot
  rw [Tags.comap_depth]
  exact bracket_le_jacobson (div_pos hs (lp p))

private lemma one_of_lt (hs : 0 < s) (x : Gauge n E R)
    (h : ∀ t, 0 < t → t < s → Close (I t) (mk A x) (mk A 1)) :
    Close (I s) (mk A x) (mk A 1) := by
  have u t ht lt := (silt_close_one _ (loc ht) x).mp (h t ht lt)
  rw [silt_close_one _ (loc hs)]
  exact ⟨fun e i j => int_of_lt hs _ fun t ht lt => (u t ht lt).1 e i j,
    fun e i j => int_of_lt hs _ fun t ht lt => (u t ht lt).2 e i j⟩

/-- Agreement through any positive depth is equivalently agreement at all
smaller positive depths in a cofinal set (e.g. value group). -/
public lemma close_iff_cofinal (hs : 0 < s) (V : Set ℝ)
    (hV : ∀ t, 0 < t → t < s → ∃ u ∈ V, t ≤ u ∧ u < s)
    (X Y : Coset n E A R) :
    Close (I s) X Y ↔ ∀ t ∈ V, 0 < t → t < s → Close (I t) X Y := by
  refine ⟨fun h _ _ _ lt => h.mono (anti lt.le), ?_⟩
  cases X with | mk x =>
  cases Y with | mk y =>
  intro h
  have q : Close (I s) (mk A (y⁻¹ * x)) (mk A 1) := by
    refine one_of_lt hs _ fun t ht lt => ?_
    obtain ⟨u, hu, le, us⟩ := hV t ht lt
    have w := (h u hu (ht.trans_le le) us).mono (anti le)
    simpa only [smul_mk, inv_mul_cancel] using w.smul (x := y⁻¹) (y := y⁻¹) rfl
  simpa only [smul_mk, mul_inv_cancel_left, mul_one] using q.smul (x := y) (y := y) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Coset

