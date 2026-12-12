module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.ColdLimit

/-!
# Mask segments are chords
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor.Flat Tensor ShiftedLattice
open scoped unitInterval

namespace ColdLimit
variable {ι : Type} {v : Profile} {s : Season ι}
variable {X : ThermalReg s.thermalScale} [Sound] {g : ColdLimit v}

def Clock {U : Ultrafilter ι} (t : I) (f g : ℝ → RealGerm U) : Prop :=
  ∀ r, f (t * r) ≤ algebraMap ℝ _ (t:ℝ) * g r

theorem Painted.left_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock t (call x z) (call x y) ∧ Clock t (call z x) (call y x) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call (h.left g) h 0 r
  · simpa only [ray, mul_zero, zero_add, call_zero, gap_self] using g.convex_call h (h.left g) 0 r

theorem Painted.right_clock {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) :
    Clock (σ t) (call y z) (call y x) ∧ Clock (σ t) (call z y) (call x y) := by
  constructor <;> intro r
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call (h.right g) h r 0
  · simpa only [ray, mul_zero, add_zero, call_zero, gap_self, unitInterval.coe_symm_eq]
      using g.convex_call h (h.right g) r 0

lemma Clock.thin {t : I} {x y x' y' : g.Pad X}
    (h : Clock t (call x' y') (call x y)) (k : Thin x y) :
    Thin x' y' := by
  obtain ⟨f, hf, hk⟩ := k
  refine ⟨f, hf, fun r hr => (call_anti x' y' (mul_le_of_le_one_left hr t.2.2)).trans
    ((h r).trans ((mul_le_of_le_one_left (call_nonneg x y r) ?_).trans (hk r hr)))⟩
  rw [← map_one (algebraMap ℝ _)]
  exact HeightGroup.strictMono_liftH.monotone t.2.2

theorem Painted.same {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) (k : Same x y) : Same x z :=
  ⟨h.left_clock.1.thin k.1, h.left_clock.2.thin k.2⟩

abbrev Room (g : ColdLimit v) (X : ThermalReg s.thermalScale) :=
  Presentation.Space (g.model s).W ((g.model s).post X)

lemma Clock.lower {t : I} {x y x' y' : g.Room X}
    (h : Clock t (call x'.val y'.val) (call x.val y.val)) (r : ℝ) :
    call x' y' (t * r) ≤ t * call x y r := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm (g.model s).W.U)).le_iff_le.mp
  rw [Component.liftH_call]
  change _ ≤ algebraMap ℝ _ _
  rw [map_mul, show algebraMap ℝ _ (call x y r) = _ from Component.liftH_call x y r]
  exact h r

lemma dist_clock {t : I} {x y z : g.Room X}
    (h : Clock t (call x.val z.val) (call x.val y.val) ∧
      Clock t (call z.val x.val) (call y.val x.val)) :
    dist z x ≤ t * dist x y := by
  by_cases ht : (t:ℝ) = 0
  · have h₁ := h.1.lower 0
    have h₂ := h.2.lower 0
    rw [ht, zero_mul, zero_mul, call_zero] at h₁ h₂
    have he : z = x := le_antisymm (gap_eq_zero.mp (h₁.antisymm (gap_nonneg ..)))
      (gap_eq_zero.mp (h₂.antisymm (gap_nonneg ..)))
    simp [he, ht]
  rw [← CAT.dist_chord_left]
  apply dist_le_of_call <;> intro r <;> rw [← mul_div_cancel₀ r ht]
  · rw [call_from_chord]
    exact h.2.lower _
  · rw [call_to_chord]
    exact h.1.lower _

theorem chord_painted {t : I} {x y z : g.Room X}
    (h : g.Painted t x.val y.val z.val) : CAT.chord x y t = z := by
  symm
  apply CAT.eq_chord (dist_clock h.left_clock)
  rw [dist_comm x y]
  exact dist_clock h.right_clock

/-! ## Applying paint -/

open Figure

def legs (e x y : ℝ) : Legs := (x*e,y*e)

omit [Sound] in
lemma mix_legs (e x y : ℝ) (t : I) :
    mix t (legs e x y) = ray x y t * e := by
  simp only [mix, legs, ray]; ring

omit [Sound] in
lemma legs_bound (e : ℝ) (he : 0 ≤ e) (x y : ℝ) {R : ℝ}
    (h : max |x| |y| ≤ R) : BoundedLegs (R*e) (legs e x y) := by
  simpa only [BoundedLegs, legs, abs_mul, abs_of_nonneg he,
    ← max_le_iff, ← max_mul_of_nonneg _ _ he]
    using mul_le_mul_of_nonneg_right h he

abbrev pane (g : ColdLimit v) (p : Figure s X) : g.Pad X := p.lat (g.model s)

lemma painted_path (f : I → g.Pad X) (F : ∀ i, Patch (X i))
    (h : ∀ t : I, g.Frozen (fun i => (F i).tile (t:ℝ)) (f t))
    (t : I) : g.Painted t (f 0) (f 1) (f t) :=
  ⟨F, h 0, h 1, h t⟩

variable [HasInterchange]
variable (g)

lemma frozen_pane (p : Figure s X) (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (p.tile i)) :
    g.Frozen f (g.pane p) :=
  frosted_of_cover g _ p.gem f R h

variable [Frames] (hX : X.Warm) (c : ∀ i, Config (X i))

lemma painted_signed (a b a' b' : ℝ) (t : I) :
    g.Painted t
      (g.pane (signed hX c a b)) (g.pane (signed hX c a' b'))
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
  let R := max (max |a| |a'|) (max |b| |b'|)
  choose F hF using fun i =>
    g.paint.signed (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_left ..))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_right ..))
  have h : ∀ t : I, g.Frozen (fun i => (F i).tile t)
      (g.pane (signed hX c (ray a a' t) (ray b b' t))) := by
    intro t
    refine g.frozen_pane _ _ R (fun i => ?_)
    have he := hF i t t.property
    rw [mix_legs, mix_legs] at he
    exact he
  simpa [ray] using painted_path (fun t => g.pane (signed hX c (ray a a' t) (ray b b' t))) F h t

def Color (f : ∀ i, Tile ((X ◇ X) i)) (a b u w : ℝ) : Prop :=
  (u ≤ w → g.Frozen f (g.pane (west hX c a b u w))) ∧
  (w ≤ u → g.Frozen f (g.pane (east hX c a b u w)))

lemma color_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) :
    ∃ F : ∀ i, Patch ((X ◇ X) i), ∀ t : I, g.Color hX c (fun i => (F i).tile t)
      (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t) := by
  let R := max (max (max |a| |a'|) (max |b| |b'|)) (max (max |u| |u'|) (max |w| |w'|))
  choose F hF using fun i =>
    g.paint.across (R := R * s.eps i) (c i)
      (legs_bound _ (s.eps_pos i).le a a' (le_max_of_le_left (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le b b' (le_max_of_le_left (le_max_right ..)))
      (legs_bound _ (s.eps_pos i).le u u' (le_max_of_le_right (le_max_left ..)))
      (legs_bound _ (s.eps_pos i).le w w' (le_max_of_le_right (le_max_right ..)))
      ⟨mul_le_mul_of_nonneg_right h (s.eps_pos i).le,
        mul_le_mul_of_nonneg_right h' (s.eps_pos i).le⟩
  refine ⟨F, fun t => ⟨fun h => g.frozen_pane _ _ R (fun i => ?_),
    fun h => g.frozen_pane _ _ R (fun i => ?_)⟩⟩
  all_goals
    have he := hF i t t.property
    rw [mix_legs, mix_legs, mix_legs, mix_legs] at he
  · exact he.1 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)
  · exact he.2 (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

lemma painted_chart {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b')
    (u w u' w' : ℝ) (t : I) :
    g.Painted t
      (g.pane (chart hX c a b u w)) (g.pane (chart hX c a' b' u' w'))
      (g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h' u w u' w'
  let f (t : I) := g.pane (chart hX c (ray a a' t) (ray b b' t) (ray u u' t) (ray w w' t))
  have hf (t : I) : g.Frozen (fun i => (F i).tile t) (f t) := by
    unfold f chart
    split
    · next h => exact (hF t).1 h
    · next h => exact (hF t).2 (not_le.mp h).le
  simpa [f, ray] using painted_path f F hf t

lemma chart_tie {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    g.pane (west hX c a b u u) = g.pane (east hX c a b u u) := by
  obtain ⟨F,hF⟩ := g.color_chart hX c h h u u u u
  have he := hF 0
  simp [ray] at he
  exact g.paint_uniq (he.1 le_rfl) (he.2 le_rfl)

lemma straight (hc : (g.model s).OK) : Straight (g.model s) where
  tie hX c _ _ h u := pt_eq _ hc (g.chart_tie hX c h u)
  chord_signed hX c a b a' b' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_signed ..
  chord_chart hX c _ _ _ _ h h' u w u' w' p := by
    apply chord_painted (g := g)
    rw [val_pt _ _ hc, val_pt _ _ hc, val_pt _ _ hc]
    exact g.painted_chart hX c h h' u w u' w' p

/-! ## Qualifying by painting -/

variable [HasCellAction]

abbrev InRoom (p : Figure s X) : Prop :=
  Same (origin _ _) (g.pane p)

/-- Qualification from wires. -/
def InWires (s : Season ι) (g : ColdLimit v) : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ), g.InRoom (Figure.wire hX a)

variable (hw : InWires s g)
include hw

omit [HasCellAction] [HasInterchange] in
lemma in_diag (a : ℝ) : g.InRoom (signed hX c a a) := by
  change Same _ ((Series.signed c a a).lat _)
  rw [Series.lat_diag]
  exact hw hX a

lemma in_west {a b u : ℝ} (h : a < b) (hu : u = (a+b)/2) :
    g.InRoom (west hX c a b u u) := by
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hp := g.painted_chart hX c h.le h.le a b b a t
  have hd (x) : ray x x t = x := by unfold ray; ring
  have hm : ray a b t = u := by rw [hu]; unfold ray t; dsimp; ring
  have hn : ray b a t = u := by rw [hu]; unfold ray t; dsimp; ring
  rw [hd, hd, hm, hn, chart, ite_eq_left h.le, chart, ite_eq_right h.not_ge, chart, ite_eq_left le_rfl] at hp
  have h₀ : g.InRoom (west hX c a b a b) :=
    Series.same_prod (g.in_diag hX c hw a) (g.in_diag hX c hw b)
  have h₁ : g.InRoom (east hX c a b b a) := by
    change Same _ ((Series.relabel (west hX c a b a b).toSeries
      (Y := X ◇ X) (fun i => (c i).shear)).lat _)
    rw [Series.lat_relabel]
    exact same_gate h₀ _
  exact h₀.trans (hp.same (h₀.symm.trans h₁))

lemma in_signed_pair {a u : ℝ} (h : a < u) :
    g.InRoom (signed hX c a u) ∧ g.InRoom (signed hX c u a) := by
  let b := 2*u-a
  let p := signed hX c a u
  let q := signed hX c b u
  have hw₀ : g.InRoom (p.prod q) := g.in_west hX c hw (by dsimp [b]; linarith) (by dsimp [b]; ring)
  have hw₁ : g.InRoom ((p.wing c).prod q) := by
    change Same _ (((p.toSeries.wing c).prod q.toSeries).lat _)
    rw [Series.lat_wing_prod]
    exact same_gate hw₀ _
  have hs := (Series.same_prod_right (g.model s) p.toSeries (p.toSeries.wing c) q.toSeries).mp
    (hw₀.symm.trans hw₁)
  change Same (g.pane p) (((Series.signed c a u).wing c).lat _) at hs
  rw [Series.lat_wing_signed] at hs
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have hs' := (g.painted_signed hX c a u u a t).same hs
  rw [show ray u a t = ray a u t by unfold ray t; dsimp; ring] at hs'
  have hk := (g.in_diag hX c hw _).trans hs'.symm
  exact ⟨hk, hk.trans hs⟩

theorem ok : (g.model s).OK where
  signed hX c a b := by
    rcases lt_trichotomy a b with h|rfl|h
    · exact (g.in_signed_pair hX c hw h).1
    · exact g.in_diag hX c hw a
    · exact (g.in_signed_pair hX c hw h).2
