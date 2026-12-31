module

public import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry

/-!
# Two-temperature edits

Paper 4, "The price of one coordinate". Auxiliary digit lattice calculation.
We release some columns prematurely while keeping the other columns pinned
at full temperature, by intersecting endpoints of two regular rays.

Here: sorting an arbitrary pair of shells by meet/join contracts directed
digit gaps and hence also contracts squared distances. At an aligned pair of
ties (joining one ray endpoint to a cooler endpoint of a second ray
amounts — equally — to cooling the first), sorting *preserves* total squared
norm: ordinary two-block orthogonality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack

open Digit MeasureTheory Set

variable {A : Type} [Lattice A] (g : Geometry A) [g.Laws]
  {x y z x' y' : A}

theorem sort_gap (hx : g.valid x) (hy : g.valid y)
    (hx' : g.valid x') (hy' : g.valid y') :
    g.gap (x ⊓ y) (x' ⊓ y') + g.gap (x ⊔ y) (x' ⊔ y') ≤
      g.gap x x' + g.gap y y' := by
  rw [g.gap_via_cost_sup (g.valid_inf hx hy) (g.valid_inf hx' hy'),
      g.gap_via_cost_sup (g.valid_sup hx hy) (g.valid_sup hx' hy'),
      g.gap_via_cost_sup hx hx', g.gap_via_cost_sup hy hy',
      show (x ⊔ y) ⊔ (x' ⊔ y') = (x ⊔ x') ⊔ (y ⊔ y') by ac_rfl]
  have hx₁ := g.valid_sup hx hx'
  have hy₁ := g.valid_sup hy hy'
  have hx₂ := g.valid_sup (g.valid_inf hx hy) (g.valid_inf hx' hy')
  have hy₂ := g.valid_inf hx₁ hy₁
  have e := g.cost_le hx₂ hy₂ <| g.gap_of_le hx₂ hy₂ <|
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  linarith only [g.cost_inf_add_cost_sup hx' hy', g.cost_inf_add_cost_sup hx₁ hy₁, e]

theorem gap_meet_le (hz : g.valid z) (hx : g.valid x) (hy : g.valid y) :
    g.gap z (x ⊓ y) ≤ g.gap z x + g.gap z y := by
  have h := sort_gap g hz hz hx hy
  rw [inf_idem, sup_idem] at h
  exact (le_add_of_nonneg_right (g.gap_nonneg hz (g.valid_sup hx hy))).trans h

theorem gap_meet_eq (hz : g.valid z) (hx : g.valid x) (hy : g.valid y)
    (h : g.gap z y = 0) :
    g.gap z (x ⊓ y) = g.gap z x := by
  have hm := g.valid_inf hx hy
  apply le_antisymm ((gap_meet_le g hz hx hy).trans (by rw [h, add_zero]))
  exact g.gap_le_right hz hm hx (g.gap_of_le hm hx inf_le_left)

theorem sort_dSq (hx : g.valid x) (hy : g.valid y)
    (hx' : g.valid x') (hy' : g.valid y') :
    g.dSq (x ⊓ y) (x' ⊓ y') + g.dSq (x ⊔ y) (x' ⊔ y') ≤
      g.dSq x x' + g.dSq y y' := by
  have aux {x y x' y'} (hx : g.valid x) (hy : g.valid y) (hx' : g.valid x') (hy' : g.valid y') :
      g.sweep (x ⊓ y) (x' ⊓ y') + g.sweep (x ⊔ y) (x' ⊔ y') ≤
        g.sweep x x' + g.sweep y y' := by
    have hi := g.integrableOn_gap_delta (g.valid_inf hx hy) (g.valid_inf hx' hy') 0
    have hj := g.integrableOn_gap_delta (g.valid_sup hx hy) (g.valid_sup hx' hy') 0
    have hk := g.integrableOn_gap_delta hx hx' 0
    have hl := g.integrableOn_gap_delta hy hy' 0
    unfold Geometry.sweep
    rw [← integral_add hi hj, ← integral_add hk hl]
    apply integral_mono (hi.add hj) (hk.add hl)
    intro u
    simp only [Pi.add_apply, g.delta_inf, g.delta_sup]
    exact sort_gap g (g.valid_delta u hx) (g.valid_delta u hy) hx' hy'
  rw [g.dSq_sweep (g.valid_inf hx hy) (g.valid_inf hx' hy'),
      g.dSq_sweep (g.valid_sup hx hy) (g.valid_sup hx' hy'),
      g.dSq_sweep hx hx', g.dSq_sweep hy hy']
  linarith only [aux hx hy hx' hy', aux hx' hy' hx hy]

lemma congr_dSq (hx : g.valid x) (hy : g.valid y) (hz : g.valid z)
    (h : g.rank x y = 0) : g.dSq z x = g.dSq z y := by
  rw [g.dSq_sweep hz hx, g.dSq_sweep hz hy,
    g.sweep_congr_left hx hy hz h, g.sweep_congr_right hz hx hy h]

/-- Two nested rays. `Y` is the detector. Through duration `T`, `X`
sees larger modules. -/
structure Mirror (T a b : ℝ) (X Y : ℝ → A) : Prop where
  top : g.Ray T a X
  bot : g.Ray T b Y
  sub {s} (hs : s ∈ Icc 0 T) : g.gap (Y s) (X s) = 0

namespace Mirror

variable {g} {T a b : ℝ} {X Y : ℝ → A} (h : Mirror g T a b X Y)
  {t c t' c' : ℝ}

include h

lemma window (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) :
    g.Window 0 t (X t ⊓ Y c) := by
  have hx := h.top.window ht
  have hy := (h.bot.window ⟨hc.1, hc.2.trans ht.2⟩).mono le_rfl hc.2
  have hm := g.valid_inf hx.valid hy.valid
  refine ⟨hm, g.gap_zero_trans hm hx.valid (g.valid_delta _ g.valid_std)
    (g.gap_of_le hm hx.valid inf_le_left) hx.lo, ?_⟩
  rw [gap_meet_eq g (g.valid_delta _ g.valid_std) hx.valid hy.valid hy.hi, hx.hi]

lemma glaze (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) :
    g.gap (Y t) (X t ⊓ Y c) = 0 := by
  have hx := (h.top.window ht).valid
  have hy := (h.bot.window ⟨hc.1, hc.2.trans ht.2⟩).valid
  rw [gap_meet_eq g (h.bot.window ht).valid hx hy (h.bot.gap hc.1 hc.2 ht.2), h.sub ht]

lemma tie (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) : g.rank (X t ⊔ Y c) (X c) = 0 := by
  have h' : c ∈ Icc 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  have hx := (h.top.window ht).valid
  have hw := h.bot.window h'
  have hc' := (h.top.window h').valid
  have hz := g.valid_sup hx hw.valid
  have hd := g.valid_delta c g.valid_std
  rw [g.rank_eq_zero_iff hz hc']
  refine ⟨g.gap_from_sup hx hw.valid hc' (h.top.gap hc.1 hc.2 ht.2) (h.sub h'),?_⟩
  rw [g.gap_congr_left hc' (g.valid_sup hx hd) hz (h.top.rank_clip hc.1 hc.2 ht.2)]
  exact g.gap_from_sup hx hd hz (g.gap_of_le hx hz le_sup_left)
    (g.gap_zero_trans hd hw.valid hz hw.hi (g.gap_of_le hw.valid hz le_sup_right))

lemma cost (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) :
    g.cost (X t ⊓ Y c) = t * a + c * (b-a) := by
  have he : c ∈ Icc 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  have hx := (h.top.window ht).valid
  have hy := (h.bot.window he).valid
  have e := g.abs_cost_sub_le (g.valid_sup hx hy) (h.top.window he).valid
  rw [h.tie ht hc, h.top.cost he, abs_nonpos_iff] at e
  linarith only [g.cost_inf_add_cost_sup hx hy, h.top.cost ht, h.bot.cost he, e]

lemma metric (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t)
    (ht' : t' ∈ Icc 0 T) (hc' : c' ∈ Icc 0 t') :
    g.dSq (X t ⊓ Y c) (X t' ⊓ Y c') ≤
      (t-t')^2 * a + (c-c')^2 * (b-a) := by
  have e : c ∈ Icc 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  have e' : c' ∈ Icc 0 T := ⟨hc'.1,hc'.2.trans ht'.2⟩
  have hx := (h.top.window ht).valid
  have hy := (h.bot.window e).valid
  have hx' := (h.top.window ht').valid
  have hy' := (h.bot.window e').valid
  have k := sort_dSq g hx hy hx' hy'
  rw [congr_dSq g (g.valid_sup hx' hy') (h.top.window e').valid (g.valid_sup hx hy) (h.tie ht' hc'),
      g.dSq_comm _ (X c'),
      congr_dSq g (g.valid_sup hx hy) (h.top.window e).valid (h.top.window e').valid (h.tie ht hc),
      h.top.dSq e e', h.top.dSq ht' ht, h.bot.dSq e' e] at k
  linarith only [k]

private lemma gap_equal (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) (u : ℝ) :
    g.gap (g.delta u g.std) (X t ⊓ Y c) + g.gap (g.delta u g.std) (X c) =
      g.gap (g.delta u g.std) (X t) + g.gap (g.delta u g.std) (Y c) := by
  have e : c ∈ Icc 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  have hx := (h.top.window ht).valid
  have hy := h.bot.window e
  have hz := h.top.window e
  have hm := g.valid_inf hx hy.valid
  have hd := g.valid_delta c g.valid_std
  have hu := g.valid_delta u g.valid_std
  rcases le_total c u with hc' | hc'
  · have xy := g.gap_delta_of_le g.valid_std hc'
    have uy := g.gap_zero_trans hu hd hy.valid xy hy.hi
    rw [gap_meet_eq g hu hx hy.valid uy, g.gap_zero_trans hu hd hz.valid xy hz.hi, uy]
  apply le_antisymm
  · have k := sort_gap g hu hu hx hy.valid
    rw [inf_idem, sup_idem, g.gap_congr_right hu (g.valid_sup hx hy.valid) hz.valid (h.tie ht hc)] at k
    exact k
  · have q := g.gap_delta_of_le g.valid_std hc'
    rw [g.gap_via_gap hu hd hx q, g.gap_via_gap hu hd hm q,
      gap_meet_eq g hd hx hy.valid hy.hi, sup_comm _ (X t),
      g.gap_congr_right hu hz.valid (g.valid_sup hx hd) (h.top.rank_clip hc.1 hc.2 ht.2)]
    have r := g.gap_le_right hu (g.valid_sup hd hm) hy.valid <|
      g.gap_from_sup hd hm hy.valid hy.hi (g.gap_of_le hm hy.valid inf_le_right)
    linarith only [r]

lemma norm (ht : t ∈ Icc 0 T) (hc : c ∈ Icc 0 t) :
    g.dSq (X t ⊓ Y c) g.std = t^2 * a + c^2 * (b-a) := by
  have e : c ∈ Icc 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  suffices h' : g.dSq g.std (X t ⊓ Y c) + g.dSq g.std (X c) =
      g.dSq g.std (X t) + g.dSq g.std (Y c) by
    rw [g.dSq_comm]
    linarith only [h', h.top.dSq_std ht, h.top.dSq_std e, h.bot.dSq_std e]
  have hx := h.top.window ht
  have hy := h.bot.window e
  have hz := h.top.window e
  have hm := h.window ht hc
  have int := fun {z} (k : g.valid z) => g.integrableOn_gap_delta g.valid_std k 0
  rw [g.dSq_sweep_std hm, g.dSq_sweep_std hz, g.dSq_sweep_std hx, g.dSq_sweep_std hy,
    ← mul_add, ← mul_add]
  unfold Geometry.sweep
  rw [← integral_add (int hm.valid) (int hz.valid),
    ← integral_add (int hx.valid) (int hy.valid)]
  simp only [h.gap_equal ht hc]

end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
