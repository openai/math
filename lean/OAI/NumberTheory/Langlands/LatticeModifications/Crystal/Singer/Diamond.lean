module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Trill
public import OAI.NumberTheory.Langlands.LatticeModifications.DiamondLipschitz

/-! Spilling through the middle interval of a diamond product. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open CategoryTheory.Langlands

open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  {X Y : C}

local notation "prof" => Length.profile (len C)

private lemma prof_top (X : C) (t) : prof X t ≤ prof X 0 := by
  rw [← Length.profile_clamp]
  exact (len C).profile_anti X (le_max_right ..)

private lemma prod_int (X Y : C) (h a b : ℝ) :
    IntervalIntegrable (fun t ↦ prof X (h-t) * prof Y t) volume a b := by
  have ha : Antitone (fun t ↦ (prof X 0 - prof X (h-t)) * prof Y t) := by
    intro s t st
    apply mul_le_mul _ ((len C).profile_anti Y st)
      ((len C).profile_nonneg ..) (sub_nonneg.mpr (prof_top ..))
    exact sub_le_sub le_rfl ((len C).profile_anti X (by gcongr))
  convert (((len C).intervalIntegrable_profile Y a b).const_mul (prof X 0)).sub
    ha.intervalIntegrable using 1
  funext t
  ring

private lemma trill_int (X : C) (c u v : Sb Y) (h a b : ℝ) :
    IntervalIntegrable (fun t ↦ prof X (h-t) * trill c u v t) volume a b := by
  simp_rw [trill, mul_sub]
  exact (prod_int ..).sub (prod_int ..)

private lemma middle {a w H : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) (hH : a+w ≤ H)
    {x y : ℝ → ℝ}
    (ix : IntervalIntegrable x volume a (a+w))
    (iy : IntervalIntegrable y volume a (a+w))
    (ip : ∀ l r, IntervalIntegrable (fun t ↦ x t * y t) volume l r)
    {A B : ℝ}
    (hx : ∀ t, 0 ≤ t → x t ∈ Set.Icc 0 A)
    (hy : ∀ t, 0 ≤ t → y t ∈ Set.Icc 0 B)
    (S P : ℝ) :
    S * (∫ t in a..a+w, y t) + P * (∫ t in a..a+w, x t) -
      w * (max A S * max B P) ≤ ∫ t in 0..H, x t * y t := by
  have hi := (iy.const_mul S).add (ix.const_mul P)
  calc
    _ = ∫ t in a..a+w, S * y t + P * x t - (max A S * max B P) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_add (iy.const_mul S)
          (ix.const_mul P), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, smul_eq_mul, add_sub_cancel_left]
    _ ≤ ∫ t in a..a+w, x t * y t := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hi.sub intervalIntegrable_const) (ip ..) fun t ht ↦ ?_
      obtain ⟨hx₀, hx₁⟩ := hx t (ha.trans ht.1)
      obtain ⟨hy₀, hy₁⟩ := hy t (ha.trans ht.1)
      linarith only [
        mul_nonneg (sub_nonneg.mpr (hx₁.trans (le_max_left A S)))
          (sub_nonneg.mpr (hy₁.trans (le_max_left B P))),
        mul_le_mul_of_nonneg_right (le_max_right A S) hy₀,
        mul_le_mul_of_nonneg_right (le_max_right B P) hx₀]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_interval ha (by linarith) hH ?_ (ip ..)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (hx t ht.1.le).1 (hy t ht.1.le).1

variable [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  [Subsingleton (Eval C)]

public lemma rk_diamond {h} (hh : 0 ≤ h) {x : Sb X} {y : Sb Y}
    (hx : Killed h x.obj) (hy : Killed h y.obj) :
    rk (diamond h x y) = ∫ t in 0..h, prof x.obj (h-t) * prof y.obj t := by
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure (evalLaw C)
  rw [Sb.rk_eq, ← evlen_eq_scalar e]
  exact diamond_length e hh hx hy

public lemma gap_diamond {h} (hh : 0 ≤ h) {x : Sb X} {u v : Sb Y}
    (hx : Killed h x.obj) (hu : Killed h u.obj) (hv : Killed h v.obj)
    (c : Sb Y) :
    gap (diamond h x (c.proj.push u)) (diamond h x (c.proj.push v)) =
      ∫ t in 0..h, prof x.obj (h-t) * trill c u v t := by
  have hv' := killed_cut_push hv c.proj
  rw [gap_eq, ← diamond_sup_right hx (killed_cut_push hu _) hv',
    ← Mor.push_sup, rk_diamond hh hx (killed_cut_push (killed_cut_sup hu hv) _),
    rk_diamond hh hx hv', ← intervalIntegral.integral_sub (prod_int ..) (prod_int ..)]
  simp only [trill, mul_sub]

public lemma diamond_middle {b : Tempo} (hb : b.Valid)
    {x : Sb X} {u v : Sb Y}
    (hx : Killed b.H x.obj) (hu : Killed b.H u.obj) (hv : Killed b.H v.obj)
    (d : Sb X) (c : Sb Y) {p} (hp : p ≤ v) (S P : ℝ) :
    S * (charge c u v b.x - charge c u v (b.x+b.w)) +
      P * (gap (tail b.y x) d - gap (tail (b.y+b.w) x) d) -
      b.w * (max (crown x) S * max (crown (p.proj.push u)) P)
      ≤ gap (diamond b.H (d.proj.push x) (c.proj.push u))
          (diamond b.H (d.proj.push x) (c.proj.push v)) := by
  have hh : b.x+b.w ≤ b.H := by unfold Tempo.H; linarith [hb.y]
  have ha := add_nonneg hb.x hb.w.le
  rw [gap_diamond (ha.trans hh) (killed_cut_push hx _) hu hv, ← integral_trill _ _ _ hb.x ha]
  have hi : (∫ t in b.x..b.x+b.w, prof (d.proj.push x).obj (b.H-t)) =
      gap (tail b.y x) d - gap (tail (b.y+b.w) x) d := by
    rw [intervalIntegral.integral_comp_sub_left,
      show b.H - (b.x+b.w) = b.y by unfold Tempo.H; ring,
      show b.H - b.x = b.y+b.w by unfold Tempo.H; ring,
      Length.integral_profile _ _ hb.y (add_nonneg hb.y hb.w.le), h_tail, h_tail]
    ring
  rw [← hi]
  have hm : Monotone fun t ↦ prof (d.proj.push x).obj (b.H-t) :=
    fun _ _ h ↦ (len C).profile_anti _ (by gcongr)
  exact middle hb.x hb.w.le hh hm.intervalIntegrable (integrable_trill ..)
    (trill_int _ _ _ _ _)
    (fun _ _ ↦ ⟨(len C).profile_nonneg .., (prof_top ..).trans (crown_push _ _)⟩)
    (fun _ ht ↦ trill_bound _ _ _ hp ht) S P

public lemma diamond_truncated {b : Tempo} (hb : b.Valid)
    {x d : Sb X} {y : Sb Y} (c : Sb Y)
    (hx : tail b.y x ≤ d) (hy : Killed b.H y.obj) :
    rk (diamond b.H (d.proj.push x) (c.proj.push y)) ≤
      crown x * gap (tail (b.x+b.w) y) c := by
  have hx' : Killed b.y (d.proj.push x).obj := by
    rw [killed_iff_tail, tail_push, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
    exact hx
  rw [show b.H = b.y+(b.x+b.w) by unfold Tempo.H; ring] at hy ⊢
  have ht := add_nonneg hb.x hb.w.le
  have hy' := killed_cut_push hy c.proj
  rw [diamond_subdivide hb.y ht hx' hy']
  have h := diamond_gap_right hx' (killed_cut_tau hb.y ht hy')
    (b := ⊥) (killed_cut_iff.mpr bot_le)
  rw [diamond_bot_right, gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero] at h
  apply h.trans
  change crown _ * gap (tail _ _) ⊥ ≤ _
  rw [tail_push, Mor.gap_gc, Mor.pull_bot, Sb.ker_proj]
  exact mul_le_mul_of_nonneg_right (crown_push ..) (gap_nonneg ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
