module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Glaze
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Pricing.Plate
public import OAI.NumberTheory.Langlands.Digit.GenOn

/-!
# Assembly at physical slopes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands Digit _root_.Filter MeasureTheory Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio

open Pricing Play Store Transport

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {I : Type} [Fintype I]

abbrev Bank (p n : ℕ) [Fact p.Prime] (I : Type) := ℤ → F p → DShell p (Vec p n I)

def slope (d : Dial p n) (j) (u) := d.factor u * d.g.price j

omit [Fact p.Prime] in lemma slope_pos (d : Dial p n) (j u) :
    0 < slope d j u := mul_pos (d.fp u) (d.g.pos j)

structure Chute (H : Hall p) (c : I → Shade) (B : Gp p → Dress p I)
    (d : Dial p n) (W : Bank p n I) : Prop where
  step (j) : StepOn (fun u z => W j z u) (slit p)
  glaze (j u) : Glaze H c B d.t (slope d j u) (fun z => W j z u)
  excess (j z) : H.ch.In z → H.ch.Contact z (min (4 * d.t.D) (d.g.price j - 1)) → ∀ u,
    excess d.t c (slope d j u) (slope d (j + 1) u) (W j z u) (W (j + 1) z u) ≤
      if d.g.pie u = d.g.res j then d.bill j u else 0

variable {H : Hall p} {c : I → Shade} {B : Gp p → Dress p I}
variable {d : Dial p n} {W : Bank p n I}

lemma Display.chute [PeriodAPI] (D : Display n H c B d.T d.g d.t) :
    ∃ W, Chute H c B d W := by
  choose W h e using D.unroll d.clear d.k
  exact ⟨fun j z u => W (d.g.pie u) j z, fun j => d.g.pie_step.map (fun i => W i j),
    fun j u => h _ _, fun j z hz hc u => e (d.g.pie u) j z hz hc⟩

namespace Chute

variable (h : Chute H c B d W)

include h
variable (j : ℤ) {z w : F p}

omit [Fintype I] in lemma cage (hz : H.ch.In z) (u) : Cage d.t (slope d j u) (W j z u) :=
  (h.glaze j u).cage z hz

lemma shell [API] (hz : H.ch.In z) : IsShell (W j z) :=
  ShellFacts.step ((h.step j).map (fun f => f z)) (fun _ _ => (h.cage j hz _).lat)

omit [Fintype I] in lemma agree (hz : H.ch.In z) (hw : H.ch.In w)
    (k : H.high.Near (H.ch.mv z) (H.ch.mv w)) : W j z = W j w :=
  funext fun u => (h.glaze j u).agree _ _ hz hw k

lemma gen [PeriodAPI] (S O) (k : Within H S O) : GenOn S O (W j) := by
  refine ⟨h.step j, fun u _ => ?_⟩
  simpa only [Garnished, frobRaw_zero] using (h.glaze j u).gen S O k 0

lemma integral (hz : H.ch.In z) : W j z ≤ (fun _ => std p _) :=
  fun u => (between_std_iff.mp ((h.cage j hz u).bounds (slope_pos d j u).le)).2

lemma window : ∃ k, 0 ≤ k ∧ ∀ z, H.ch.In z → BetweenOn 0 k (W j z) (-logP p) 0 := by
  obtain ⟨k, hk⟩ := (Set.finite_range (fun i => d.g.factor i d.k * d.g.price j * n * logP p)).bddAbove
  refine ⟨max k 0, le_max_right .., fun z hz u hu =>
    ((h.cage j hz u).bounds (slope_pos d j u).le).mono (by simp) ?_⟩
  refine le_trans ((hk (Set.mem_range_self (d.g.pie u))).trans (le_max_left _ 0)) ?_
  exact le_mul_of_one_le_right (le_max_right ..) (one_le_exp_iff.mpr (neg_nonneg.mpr hu.2))

lemma length [API] (hz : H.ch.In z) (hw : H.ch.In w) :
    (physical p _).cost (W j z) = (physical p _).cost (W j w) := by
  refine (cost_shellOn (h.shell j hz)).trans (Eq.trans ?_ (cost_shellOn (h.shell j hw)).symm)
  congr 1
  funext u
  rw [Geometry.cost, Geometry.cost]

  exact congrArg (_ * ·) (congrArg₂ (·-·) ((h.glaze j u).cost _ _ hz hw)
    ((Swap.gap_zero (h.cage j hz u).lat (isLat_std ..) (h.integral j hz u)).trans
      (Swap.gap_zero (h.cage j hw u).lat (isLat_std ..) (h.integral j hw u)).symm))

end Chute

def line (d : Dial p n) (c : I → Shade) (j) :=
  (d.g.price j * d.σ) • d.dye c

def target (d : Dial p n) (c : I → Shade) (j) := sheet p (line d c j)

omit [Fintype I] in
lemma line_good (d : Dial p n) (c : I → Shade) (j) : Good p (line d c j) :=
  (d.dye_good c).smul (mul_nonneg (d.g.pos _).le d.sp.le)

omit [Fintype I] in lemma target_apply (d : Dial p n) (c : I → Shade) (j u) :
    target d c j u = pot p n d.t c (slope d j u) := by
  rw [target, sheet, pot]
  apply congrArg (diagonal p)
  funext i k
  simp only [Track.depth, line, slope, Pi.smul_apply, smul_eq_mul, Dial.dye, Dial.X, exp_neg]
  have := d.sp
  field_simp

lemma geom_capped {X : Type} [Lattice X] (g : Geometry X) [g.Laws]
    {x y z : X} (hx : g.valid x) (hy : g.valid y) (hz : g.valid z) (a : x ≤ y) (b : y ≤ z) :
    g.dSq y z ≤ g.dSq x z := by
  unfold Geometry.dSq
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((g.integrableOn_gap_delta hy hz _).add (g.integrableOn_gap_delta hz hy _))
    ((g.integrableOn_gap_delta hx hz _).add (g.integrableOn_gap_delta hz hx _))
    measurableSet_Ioi ?_) (by norm_num)
  intro t ht
  have le : g.delta t y ≤ z := (g.delta_antitone y (show 0 ≤ t from le_of_lt ht)).trans
    ((g.delta_zero y).trans_le b)
  exact add_le_add ((g.gap_of_le (g.valid_delta _ hy) hz le).trans_le
    (g.gap_nonneg (g.valid_delta _ hx) hz)) (g.gap_le_right (g.valid_delta _ hz) hx hy
      (g.gap_of_le hx hy a))

lemma sheet_zero : sheet p (0 : Track I n) = fun _ => std p _ := by
  funext u
  have : (0 : Track I n).depth u = (fun _ _ => 0) := by funext i j; simp [Track.depth]
  rw [sheet, this, diagonal.const, bar, shift_zero]

namespace Chute

variable (h : Chute H c B d W)
include h
variable (j : ℤ) {z : F p}

omit [Fintype I] in
lemma root {g} (hz : H.root g z) :
    W j z = project ((B g).act n).toAddMonoidHom (target d c j) := by
  funext u
  rw [project, target_apply]
  exact (h.glaze j u).match_root _ _ hz

variable [API]

lemma cap (hz : H.ch.In z) :
    d.w * (physical p _).dSq (W j z) (fun _ => std p _) / d.σ ^ 2 ≤
      d.g.price j ^2 * Dial.limit I d.T.q n := by
  let c₂ : I → Shade := fun _ => 2
  have x := line_good d c₂ j
  have k := geom_capped (physical p _) x.reg.shell (h.shell j hz) Good.zero.reg.shell
    (fun u => by
      change target d c₂ j u ≤ _
      rw [target_apply]
      exact (h.cage j hz u).hot)
    (by rw [sheet_zero]; exact h.integral j hz)
  rw [x.dSq Good.zero, sheet_zero, sub_zero, line, energy_smul] at k
  rw [div_le_iff₀ (sq_pos_of_pos d.sp)]
  have y : d.w * energy p (d.dye c₂) ≤ Dial.limit I d.T.q n := d.yy 0 c₂
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left k d.wp.le
    _ = _ := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left y (sq_nonneg _)
    _ = _ := by ring

lemma discount (b) (hz : H.ch.In z)
    (hc : H.ch.Contact z (min (4 * d.t.D) (d.g.price j - 1))) :
    d.w * (physical p _).dSq (W j z) (W (j + 1) z) / d.σ ^ 2 / (2 * d.g.gap j) ≤
      d.g.gap j * (d.gram b c).yy / 2 +
        (d.T.wallet d.t.D d.g j - d.T.wallet d.t.D d.g (j + 1)) := by
  let dist := (fiber p (DA p (Vec p n I))).dSq
  let e u := dist (W j z u) (W (j + 1) z u) - dist (target d c j u) (target d c (j + 1) u)
  have t i : IsShell (target d c i) := (line_good d c i).reg.shell
  have a := ShellFacts.integrable_dSq (h.shell j hz) (h.shell (j + 1) hz)
  have c' := ShellFacts.integrable_dSq (t j) (t (j + 1))
  have disc := d.coupon j e (by
      simp only [e, mul_comm _ (exp _ ^ 2), mul_sub]
      exact a.sub c') (by
      intro u _
      unfold e
      rw [target_apply, target_apply]
      have k := h.excess j z hz hc u
      split at k
      · exact ⟨k, by intro; contradiction⟩
      · exact ⟨k.trans (d.bill_nonneg ..), fun _ => k⟩)
  simp only [e, mul_comm _ (exp _ ^ 2), mul_sub, dist] at disc
  rw [μ, slit, integral_sub a c', ←ShellFacts.dSq (h.shell j hz) (h.shell _ hz),
    ←ShellFacts.dSq (t _) (t _)] at disc
  have eq : d.g.gap j * (d.gram b c).yy / 2 =
      d.w * (physical p _).dSq (target d c j) (target d c (j + 1)) /
        d.σ ^ 2 / (2 * d.g.gap j) := by
    rw [Geometry.dSq_comm, target, target, (line_good d c _).dSq (line_good d c _),
      line, line, ←sub_smul, ←sub_mul, ←Grid.gap, energy_smul]
    have := d.sp
    have := d.g.gap_pos j
    simp only [Dial.gram]
    field_simp
  rw [eq, ←sub_le_iff_le_add', ←sub_div, ←sub_div, ←mul_sub]
  exact disc

end Chute

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio
