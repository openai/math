module

public import OAI.NumberTheory.Langlands.ClipDepth
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Clip and splitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip

open scoped Ac
open Filter
open scoped Topology

section

variable (A : Cloud) [QLinear A.C] [Wires.ExtensionKit.{0,0}]
  {d e : {x : ℝ // 0 < x}} (h : d ≤ e) {X : A.armor.B.N}

abbrev Trims (S : Sb ((A.armor.eye e).eval X)) (s : Sb ((A.armor.eye d).eval X)) :=
  (A.reduce h X).push S = (A.broaden h).sub s

theorem trims_range {Y} (f : A.armor.B.Arr Y X) :
    Trims A h ((A.armor.eye e).map f).range ((A.armor.eye d).map f).range := by
  unfold Trims
  rw [← Mor.range_seq, A.reduce_natural, (A.reduce_epic h Y).range_seq,
    (A.broaden_exact h).sub_range]

variable {A h}
  {S T : Sb ((A.armor.eye e).eval X)} {s t : Sb ((A.armor.eye d).eval X)}

theorem Trims.sup (hs : Trims A h S s) (ht : Trims A h T t) :
    Trims A h (S ⊔ T) (s ⊔ t) := by
  unfold Trims at *
  rw [Mor.push_sup, hs, ht, (A.broaden_exact h).sub_sup]

/-- A cut covers at least as well as its reduction. -/
theorem Trims.gap (hs : Trims A h S s) :
    gap ⊤ S ≤ gap ⊤ s := by
  have rich : (A.armor.eye e).Rich := (A.armor.backlit e).rich
  obtain ⟨f, rfl⟩ := rich.range S
  have eq : s = ((A.armor.eye d).map f).range :=
    (A.broaden_faithful h).sub_injective (hs.symm.trans (trims_range A h f))
  rw [eq, Langlands.gap, Langlands.gap, top_inf_eq, top_inf_eq, Sb.rk_top, Sb.rk_top,
    Bench.Eye.len_eval, Bench.Eye.len_eval, A.armor.scale, A.armor.scale]
  exact sub_le_sub le_rfl (A.armor_rk_cost_rise h f)

variable [A.Central] {w : {x : ℝ // 0 < x}} {hw : d ≤ w}
  {S' T' : Sb ((A.armor.eye w).eval X)}

/-- Cover at an outer width `w` from cover by vertical plaques in the locker of width `e`.
Use a short common width `d` and interlocking: `enterA` and `enterB` are
entry gaps for the plaques `Va` and `Vb` against screens at this depth. -/
theorem split_sup_bound
    (hs : Trims A h S s) (ht : Trims A h T t)
    (hs' : Trims A hw S' s) (ht' : Trims A hw T' t)
    (Va Vb : Sb ((A.armor.eye e).eval X)) :
    let deep := ((A.scalar e d).app ((A.armor.eye e).eval X)).push ⊤
    let enterA := gap Va (S ⊔ deep)
    let enterB := gap Vb (T ⊔ deep)
    gap ⊤ (S' ⊔ T') * (d : ℝ) ≤ (gap ⊤ (Va ⊔ Vb) + (enterA + enterB)) * (e : ℝ) := by
  intro deep _ _
  refine le_trans (mul_le_mul_of_nonneg_right (hs'.sup ht').gap d.prop.le) ?_
  rw [← gap_screen A X h (reduces_top ..) (hs.sup ht)]
  apply mul_le_mul_of_nonneg_right _ e.prop.le
  have rearr : S ⊔ T ⊔ deep = (S ⊔ deep) ⊔ (T ⊔ deep) :=
    (sup_sup_sup_comm S deep T deep |>.trans (by rw [sup_idem])).symm
  rw [rearr]
  exact (gap_triangle ..).trans (add_le_add le_rfl (le_trans
    (le_add_of_nonneg_right (gap_nonneg ..)) (gap_sup_add_gap_inf ..)))

end

private theorem split_inf_rule {L : Type} [Lattice L] [OrderTop L] [Ranked L] (a b c : L) :
    gap c (a ⊓ b) ≤ gap c a + gap c b ∧
    gap (a ⊓ b) c =
      gap c (a ⊓ b) + gap ⊤ c - gap ⊤ a - gap ⊤ b + gap ⊤ (a ⊔ b) := by
  constructor
  · have h := gap_sup_add_gap_inf c c a b
    rw [inf_idem] at h
    exact le_trans (le_add_of_nonneg_left (gap_nonneg ..)) h
  · simp only [gap, top_inf_eq]
    rw [inf_comm (a ⊓ b) c]
    have h := gap_eq a b
    rw [gap] at h
    linarith

theorem split_inf {I : Type} {u : Filter I} {w : I → ℝ}
    {L : I → Type} [∀ i, Lattice (L i)] [∀ i, OrderTop (L i)] [∀ i, Ranked (L i)]
    (a b c : ∀ i, L i)
    (hw : ∀ᶠ i in u, 0 ≤ w i)
    {r s : ℝ}
    (feeA : Tendsto (fun i => gap ⊤ (a i) / w i) u (𝓝 r))
    (feeB : Tendsto (fun i => gap ⊤ (b i) / w i) u (𝓝 s))
    (feeC : Tendsto (fun i => gap ⊤ (c i) / w i) u (𝓝 (r+s)))
    (cover : Tendsto (fun i => gap ⊤ (a i ⊔ b i) / w i) u (𝓝 0))
    (ca : Tendsto (fun i => gap (c i) (a i) / w i) u (𝓝 0))
    (cb : Tendsto (fun i => gap (c i) (b i) / w i) u (𝓝 0)) :
    Tendsto (fun i => gap (a i ⊓ b i) (c i) / w i) u (𝓝 0) ∧
    Tendsto (fun i => gap (c i) (a i ⊓ b i) / w i) u (𝓝 0) := by
  have h : Tendsto (fun i => gap (c i) (a i ⊓ b i) / w i) u (𝓝 0) := by
    have upper := ca.add cb
    rw [add_zero] at upper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (hw.mono fun i hi => div_nonneg (gap_nonneg ..) hi) (hw.mono fun i hi => ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (split_inf_rule ..).1 hi
  refine ⟨?_, h⟩
  have total := (((h.add feeC).sub feeA).sub feeB).add cover
  rw [show 0 + (r+s) - r - s + 0 = 0 by ring] at total
  refine total.congr (fun i => ?_)
  rw [(split_inf_rule ..).2, add_div, sub_div, sub_div, add_div]

end OAI.NumberTheory.Langlands.LatticeModifications.KH.Clip
