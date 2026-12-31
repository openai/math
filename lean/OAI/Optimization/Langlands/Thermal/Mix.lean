module

public import OAI.Optimization.Langlands.Thermal.SkyLimit
public import OAI.Optimization.Langlands.Thermal.HeatGrade

/-!
# Posterior collision control in the charged lattice
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

namespace Climate
variable (C : Climate)

def kick := C.θ * Real.log C.N

theorem kick_lower : C.p + 2 ≤ C.kick := by
  have log_two : 1/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  unfold kick
  rw [C.hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow]
  change _ ≤ C.θ * (C.p ^ 40 * _)
  have p := C.ppos
  calc
    _ ≤ C.p ^ 6 * (1/2) := by
      have h := C.high (by decide : 1 < 6)
      linarith [C.ten]
    _ ≤ C.p ^ 6 * Real.log 2 := by gcongr
    _ = _ := by rw [θ]; field_simp

theorem exp_kick :
    2 * Real.exp (C.p + 1) ≤ Real.exp C.kick := by
  calc
    _ ≤ Real.exp 1 * Real.exp (C.p+1) := by
      gcongr
      linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [C.kick_lower]

end Climate

namespace Legs

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {F : Legs C L} {w : ℝ} (b : F.Balanced w)

include b

theorem Balanced.cell {Y : Score L} (hY : Y.Bounded)
    (i) (e : F.X (some i) ≤ Y) {x y} (xy : x ≤ y) :
    Real.exp C.kick * (F.μ (some i) y - F.μ (some i) x - C.N * F.gap x) ≤
      C.N * ((F.fuse hY).slice xy).heat := by
  have v := C.cross_integrates 0 C.kick
  rw [sub_zero] at v
  rw [heat, ← v.2, ← integral_mul_const, ← integral_const_mul]
  apply integral_mono (v.1.mul_const _) (integrable_low _ |>.const_mul _)
  intro t
  dsimp only
  obtain ⟨c, k⟩ := ((F.fuse hY).slice xy).exists_wins t
  rw [← k.price_eq, price]
  let G := (F.fuse hY).slice xy
  have lo : F.μ (some i) c.val - F.μ (some i) x ≤ C.N * F.gap x + C.N * G.μ none c := by
    have h := av_one (fun j => sub_nonneg.mpr ((F.μ_strict (some j)).monotone c.lower)) i
    rw [Finset.expect_sub_distrib] at h
    refine h.trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ C.Npos.le
    unfold G
    rw [μ_slice]
    change F.out c.val - F.out x ≤ F.gap x + (F.μ none c.val - F.μ none x)
    have := b.gap_nonneg c.val
    unfold gap at *
    linarith
  have hi : F.μ (some i) y - F.μ (some i) c.val ≤ G.out ⊤ - G.out c := by
    rw [out, out, ← Finset.expect_sub_distrib]
    refine le_av fun j => ?_
    unfold G
    rw [μ_slice, μ_slice, RankIcc.val_top, sub_sub_sub_cancel_right]
    exact mass_inc_pos (inv_nonneg.mpr C.θpos.le) (F.bounded _) hY e c.upper
  let m := C.cross 0 C.kick t
  have hm : m = min (Real.exp (t/C.r)) (Real.exp (-t/C.θ) * C.N) := by
    unfold m Climate.cross Climate.kick
    rw [mul_div_cancel_left₀ _ C.θpos.ne', Real.exp_log C.Npos]
    simp
  calc
    _ ≤ m * (C.N * G.μ none c + (G.out ⊤ - G.out c)) :=
      mul_le_mul_of_nonneg_left (by linarith only [lo, hi]) (by rw [hm]; positivity)
    _ ≤ Real.exp (t/C.r) * (C.N * G.μ none c) +
        (Real.exp (-t/C.θ) * C.N) * (G.out ⊤ - G.out c) := by
      rw [mul_add, hm]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..)
        (mul_nonneg C.Npos.le (G.μ_nonneg ..)))
        (mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr (G.out_mono le_top)))
    _ = _ := by dsimp [G]; ring

theorem Balanced.cells {n} (v : FlagChain L n) (i : Fin n → C.Index) :
    ∑ j, (F.μ (some (i j)) (v.hi j) - F.μ (some (i j)) (v.lo j) - C.N * F.gap (v.lo j)) ≤
      C.N / (2 : ℝ) := by
  obtain ⟨Y, hY, h, hc⟩ := b.cover
  refine le_of_mul_le_mul_left ?_ (Real.exp_pos C.kick)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => b.cell hY _ (h _) (v.le j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (((F.fuse hY).slice_heat_le v).trans hc) C.Npos.le).trans ?_
  have := C.Npos
  linear_combination ((C.N:ℝ)/2) * C.exp_kick

end Legs

namespace Weather

variable (A : Weather C)

theorem chain {n} (hn : n ≠ 0) (u : FlagChain A.Cut n) :
    ∃ v : FlagChain A.Rep n, ∀ j, A.cls (v.cut j) = u.cut j := by
  choose w e using fun j => A.onto (u.cut j)
  let g (j : Fin n) (x : A.Rep) :=
    if j.succ = Fin.last n then ⊤ else x ⊔ w j.succ
  let v : Fin (n+1) → A.Rep := Fin.induction ⊥ g
  have t : v (Fin.last n) = ⊤ := by
    generalize hk : Fin.last n = k
    cases k using Fin.cases with
    | zero => exact (hn (congrArg Fin.val hk)).elim
    | succ j => simp [v, g, hk]
  have s (j : Fin n) : v j.succ = g j (v j.castSucc) := by simp [v]
  have m : Monotone v := by
    refine Fin.monotone_iff_le_succ.mpr fun j => ?_
    rw [s]
    unfold g
    split
    · exact le_top
    · exact le_sup_left
  refine ⟨⟨v, m, rfl, t⟩, fun j => ?_⟩
  change A.cls (v j) = _
  induction j using Fin.induction with
  | zero => rw [u.cut_zero]; rfl
  | succ j ih =>
    rw [s]
    unfold g
    split
    · next h => rw [h, u.cut_last, A.cls_top]
    · rw [A.cls_sup, ih, e]
      exact sup_of_le_right (u.le j)

theorem mixed : A.lens.Mixed := by
  intro n u i m b t
  by_cases h : n = 0
  · subst n
    simp
    positivity
  obtain ⟨v, e⟩ := A.chain h ⟨u, m, b, t⟩
  change ∀ j, A.cls (v.cut j) = u j at e
  change ∑ j, (A.ν (some (i j)) (u j.succ) - A.ν (some (i j)) (u j.castSucc)) ≤ _
  simp_rw [← e]
  let z (k) := v.map (fun x => x.val k) (fun _ _ h => h k) rfl rfl
  refine le_of_tendsto' (x := sky) ?_ (fun k => (A.bal k).cells (z k) i)
  refine tendsto_finsetSum _ fun j _ => ?_
  have H := ((A.lim_ν (some (i j)) (v.hi j)).sub
      (A.lim_ν (some (i j)) (v.lo j))).sub ((A.lim_zero (v.lo j)).const_mul (C.N : ℝ))
  rw [mul_zero, sub_zero] at H
  exact H

end Weather
end OAI.Optimization.Langlands.Thermal
