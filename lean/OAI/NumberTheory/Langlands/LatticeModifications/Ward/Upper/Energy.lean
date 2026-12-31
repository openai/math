module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Levels
import OAI.NumberTheory.Langlands.LatticeModifications.Integrate
import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Comparison
import Mathlib.Tactic.Module

/-!
# Rank versus crop energy (Paper 4, force:tail)

`endpoint` integrates the tail bound from the level `d` down to
a trivial offer. Then `rank` uses that estimate on subdivisions
of an increasing segment of weak polarizations (pure degree →
mixed formula bridge via Worksheet).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ward

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S}
  {M : Farm O} {X : Type*} {w : Ward M X} {D : Set X}
variable [TopologicalSpace X]
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {P : Surface X A}
  {d e : VDivR M.param} {J : EPicR M.special.gd}

namespace Upper
variable (h : w.Upper P D)
include h

lemma endpoint
    (hw : J ∈ M.special.gd.weak) (hl : J - w.polar d ∈ M.special.gd.weak) (e) :
    gap (w.tab P D d) (w.tab P D e) ≤
      ∑ i, max (w.depth * (w.C.row i).eval (d-e)) 0 * (w.σ * w.C.load J i) := by
  apply integrate_tail _ (h.exists_lower h.rich _ _)
  intro t ht
  rw [← h.tab_dip h.rich ht]
  refine (h.tail _ _ hw (by rwa [polar_dip])).mono ?_
  rw [bill,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have iff' : (w.C.row i).eval e < (w.C.row i).eval (w.dip t d) ↔
      t < w.depth * (w.C.row i).eval (d-e) := by
    simp only [dip,map_sub,map_smul,smul_eq_mul,Parameter.Touch.eval_scalar,mul_one]
    rw [lt_sub_comm,div_lt_iff₀ h.depth_pos,mul_comm w.depth]
  simp only [iff']
  split <;> simp


lemma tab_mono
    (hw : w.polar d ∈ M.special.gd.weak)
    (hle : ∀ i, (w.C.row i).eval d ≤ (w.C.row i).eval e) :
    w.tab P D d ≤ w.tab P D e := by
  refine gap_nonpos.mp ((h.endpoint hw ?_ _).trans ?_)
  · rw [sub_self]; exact M.special.gd.weak.zero_mem
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    rw [map_sub,max_eq_right
      (mul_nonpos_of_nonneg_of_nonpos h.depth_pos.le (sub_nonpos.mpr (hle i))), zero_mul]

lemma rank
    (hd : w.polar d ∈ M.special.gd.weak)
    (he : w.polar e ∈ M.special.gd.weak)
    (hle : ∀ i, (w.C.row i).eval d ≤ (w.C.row i).eval e) :
    rk (w.tab P D e) - rk (w.tab P D d) ≤ w.σ * w.C.delta w.depth w.L d e := by
  have honest := h.honest.scale h.nonneg
  rw [← Farm.Crop.scale_delta, ← honest.sheet_energy]
  refine (honest.sheet w.depth).le_energy_of_bounds
    (f := fun z => (w.L,z)) (p := fun z => rk (w.tab P D z))
    (R := fun x y => w.polar x ∈ M.special.gd.weak ∧ w.polar y ∈ M.special.gd.weak ∧
      ∀ i, (w.C.row i).eval x ≤ (w.C.row i).eval y)
    ?_ ?_ ⟨hd,he,hle⟩ (by simp [honest.sheet_vert])

  · rintro x y ⟨hx,hy,hxy⟩
    have hz : w.polar ((1/2:ℝ) • (x + y)) ∈ M.special.gd.weak := by
      rw [show w.polar ((1/2:ℝ) • (x + y)) = (1/2:ℝ) • (w.polar x + w.polar y) by
        rw [polar,polar,polar,map_smul,map_add]
        module]
      exact M.special.gd.weak.smul_mem (by norm_num) (M.special.gd.weak.add_mem hx hy)
    refine ⟨_, ⟨hx,hz,?_⟩, ⟨hz,hy,?_⟩, Prod.ext ?_ rfl⟩
    · intro i; rw [map_smul,map_add,smul_eq_mul]; linarith only [hxy i]
    · intro i; rw [map_smul,map_add,smul_eq_mul]; linarith only [hxy i]
    · change w.L = (1/2:ℝ) • (w.L+w.L); module
  · rintro x y ⟨hx,hy,hxy⟩
    rw [show rk (w.tab P D y) - rk (w.tab P D x) =
          gap (w.tab P D y) (w.tab P D x) by rw [gap,inf_eq_right.mpr (h.tab_mono hx hxy)]]
    refine (h.endpoint hy ?_ _).trans ?_
    · rw [sub_self]; exact M.special.gd.weak.zero_mem
    · unfold Worksheet.pay
      refine Finset.sum_le_sum fun i _ => ?_
      erw [max_eq_left (mul_nonneg h.depth_pos.le (by rw [map_sub]; exact sub_nonneg.mpr (hxy i))),
        ← Worksheet.charge, honest.sheet_charge, Farm.Crop.scale_load]
      exact le_rfl


lemma energy
    (hd : w.polar d ∈ M.special.gd.weak)
    (he : w.polar e ∈ M.special.gd.weak)
    (hle : ∀ i, (w.C.row i).eval d ≤ (w.C.row i).eval e) :
    gap (w.tab P D e) (w.tab P D d) ≤ w.σ * w.C.delta w.depth w.L d e := by
  rw [gap,inf_eq_right.mpr (h.tab_mono hd hle)]
  exact h.rank hd he hle

lemma paid
    (bot : rk (⊥:A) = 0)
    (hl : w.L ∈ M.special.gd.weak)
    (he : w.polar e ∈ M.special.gd.weak)
    (gain : w.σ * w.C.delta w.depth w.L 0 e ≤ rk (w.tab P D e)) :
    w.PaidUpThrough P D e := by
  intro d hd hbox
  rw [← polar_zero] at hl
  have up := h.rank hl hd (fun i => (map_zero _).le.trans (hbox i).1)
  rw [h.tab_zero,bot,sub_zero] at up
  refine le_antisymm up ?_
  rw [← h.honest.delta_trans _ _ _ d,mul_add] at gain
  linarith only [gain, h.rank hd he fun i => (hbox i).2]

end Upper
end OAI.NumberTheory.Langlands.LatticeModifications.Ward
