module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.CriticalAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Tip.TipOne

/-! Critical mixed estimate closure. -/


noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


namespace Tip

open Rows

variable (L : Laws A a V)


section

variable [Fintype ι] [DecidableEq ι]
variable {K : Set (Sq n ι)} (hc : IsCompact K) (hp : ∀ D ∈ K, Pos D)
variable {ε : ℝ}

omit [Fintype ι] [DecidableEq ι] in
private lemma small_factor [Fintype τ] {v : τ → ι} (hv : Function.Injective v)
    (hc : IsCompact K) (hp : ∀ D ∈ K, Pos D) (a : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D ∈ K, δ * factor a (D.submatrix v v) ≤ ε := by
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuousOn
    (f := fun D => factor a (D.submatrix v v)) (fun D hk =>
      ((continuousAt_factor ((hp D hk).submatrix hv) a).comp_of_eq
        ((continuous_id.matrix_submatrix v v).continuousAt (x := D)) rfl).continuousWithinAt)
  have hC : 0 < max 1 C := by positivity
  refine ⟨ε / max 1 C, by positivity, fun D dk => ?_⟩
  have hb : factor a (D.submatrix v v) ≤ max 1 C := le_max_of_le_right ((le_abs_self _).trans (h D dk))
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (div_mul_cancel₀ _ hC.ne')

include L hc hp

private lemma compact_all (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ D ∈ K, Herm A D → ∀ N : ι → ℕ, (∀ i, m ≤ N i) →
      |allVol V a D N - factor a D| ≤ ε := by
  let u : Empty → ι := Empty.elim
  have he : Function.Bijective (Sum.elim u id) := by
    constructor
    · rintro (_|x) (_|y) h <;> try contradiction
      exact congrArg _ h
    · exact fun i => ⟨.inr i,rfl⟩
  obtain ⟨δ,hδ,b⟩ := small_factor Function.injective_id hc hp a hε
  obtain ⟨m,hm⟩ := eliminate_all L he hc (fun D dk => (hp D dk).submatrix Function.injective_id) hδ
  filter_upwards [eventually_ge_atTop m] with k hk D dk hd N hn
  have h := (hm D dk hd N (fun i => hk.trans (hn i))).trans (b D dk)
  have hone : allVol V a (residual D u id) (N ∘ u) = 1 :=
    L.empty _
  rw [hone,mul_one] at h
  exact h

private lemma compact_short (hε : 0 < ε) (i : ι) :
    ∀ᶠ m in atTop, ∀ D ∈ K, Herm A D → ∀ N : ι → ℕ, (∀ k, m ≤ N k) →
      ∀ j < N i, shortVol L D N i j ≤ ε := by
  let u : Unit → ι := fun _ => i
  let v : Without i → ι := Subtype.val
  have he : Function.Bijective (Sum.elim u v) := bijective_pivot i
  have hv : Function.Injective v := Subtype.val_injective
  obtain ⟨δ,hδ,b⟩ := small_factor hv hc hp a (half_pos hε)
  obtain ⟨m,hm⟩ := eliminate_short L he hc hp hδ ()
  have hcp := hc.image_of_continuousOn (fun D dk =>
    (continuousAt_residual (u := u) ((hp D dk).submatrix hv)).continuousWithinAt)
  obtain ⟨m',hm'⟩ := one_small L hcp
    (by rintro _ ⟨D,dk,rfl⟩; exact (hp D dk).residual he.1) hδ
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop m'] with k hk hk' D dk hd N hn j hj
  have h₁ := (abs_le.mp (hm D dk hd N (fun i => hk.trans (hn _)) j hj)).2
  have h₂ := mul_le_mul_of_nonneg_left
    (hm' _ ⟨D,dk,rfl⟩ (hd.residual (hp D dk) he.1) (N ∘ u) (hk'.trans (hn i)) j hj)
    (((hp D dk).submatrix hv).factor_pos a).le
  change shortVol L D N (u ()) j ≤ ε
  linarith only [h₁,h₂,b D dk]

end

public lemma uniform_all_short [Fintype ι] {D : Sq n ι} (L : Laws A a V)
    (hd : Herm A D) (dp : Pos D) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ N : ι → ℕ, (∀ i, m ≤ N i) →
      |V.v (leaves a N D) - factor a D| ≤ ε ∧
      ∀ i j, N i * V.v (shortened a N D (pivot D i) i j) ≤ ε := by
  classical
  have hp : ∀ D' ∈ ({D} : Set _), Pos D' := by simpa
  obtain ⟨m,hm,hm'⟩ := ((compact_all L isCompact_singleton hp hε).and
    (eventually_all.mpr (compact_short L isCompact_singleton hp hε))).exists
  simp only [leaves_eq,short_eq L hd]
  exact ⟨m,fun N hn =>
    ⟨hm D rfl hd N hn,fun i j => hm' i D rfl hd N hn _ j.isLt⟩⟩

end Tip
open Tip

public theorem Laws.critical (L : Laws A a V) : Critical A a V := by
  classical
  intro κ _ K hc hp ε hε
  obtain ⟨m,hm,hm'⟩ := ((compact_all L hc hp (half_pos hε)).and
    (eventually_all.mpr (compact_short L hc hp (half_pos hε)))).exists
  refine ⟨m,?_⟩
  intro ι τ _ _ u v he D hd dp dk
  have hdp : ∀ D' ∈ ({D} : Set _), Pos D' := by simpa
  have dr := hd.residual dp he.1
  obtain ⟨l,hl⟩ := eliminate_all L he isCompact_singleton
    (fun D dk => ((hdp D dk).split he.1).right) (half_pos hε)
  choose l' hl' using eliminate_short L he isCompact_singleton hdp (half_pos hε)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop l).and
    (eventually_all.mpr fun i => eventually_ge_atTop (l' i))).exists
  have fpos := (dp.split he.1).right.factor_pos a
  refine ⟨k, fun N hn hn' => ⟨?_,?_⟩⟩
  · rw [leaves_eq, factor_split dp he]
    have h₁ := hl D rfl hd N (fun j => hk.trans (hn' j))
    have h₂ := (mul_le_mul_of_nonneg_left (hm _ dk dr (N ∘ u) hn) fpos.le)
    rw [← abs_of_pos fpos, ← abs_mul,mul_sub,abs_of_pos fpos] at h₂
    change |allVol V a D N - _| ≤ _
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
  · intro i j
    rw [short_eq L hd]
    have h₁ := (abs_le.mp (hl' i D rfl hd N (fun x => (hk' i).trans (hn' x)) j j.isLt)).2
    have h₂ := mul_le_mul_of_nonneg_left (hm' i _ dk dr (N ∘ u) hn j j.isLt) fpos.le
    linarith only [h₁,h₂]

public theorem criticalTheorem : CriticalTheorem :=
  ⟨fun L => L.critical⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
