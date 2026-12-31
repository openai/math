module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Aperture
import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Tile

/-!
# Hall prices on screen packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hum
open Filter
open scoped Ac ENNReal

open Crystal MeasureTheory Set
open scoped Pointwise Topology


variable {ι : Type} [Fintype ι]
  {C : Ac} [Abel C] [EMeasured C]
  {X : C} {s t : Set (ι → ℝ)}

private noncomputable def press (x : Screen ι X) (a : Sb X) :=
  (a ⊔ x.lo) ⊓ x.hi

private lemma press_in (x : Screen ι X) (a : Sb X) : press x a ∈ Icc x.lo x.hi :=
  ⟨le_inf le_sup_right x.lo_le_hi, inf_le_right⟩

private lemma coin (x : Screen ι X) (a : Sb X) (hs : MeasurableSet s) (hv : 0 < x.size s) :
    ENNReal.ofReal (x.size s * x.cost (press x a) s) =
      (elen C).eGap (press x a) (x.mask sᶜ) := by
  rw [Screen.cost, mul_div_cancel₀ _ hv.ne',
    ENNReal.ofReal_toReal (x.eGap_lt (press_in x a).2 (x.lo_le hs.compl)).ne]

private lemma heads (x : Screen ι X) (a : Sb X) (hs : MeasurableSet s) (hv : 0 < x.size s) :
    ENNReal.ofReal (x.size s * x.cost (press x a) s) ≤ (elen C).eGap a x.lo := by
  rw [coin x a hs hv]
  exact le_trans ((elen C).eGap_anti_right _ (x.lo_le hs.compl)) <|
    ((elen C).eGap_mono_left inf_le_left _).trans_eq ((elen C).eGap_sup_left _ le_rfl)

private lemma tails (x : Screen ι X) (a : Sb X) (hs : MeasurableSet s) (hv : 0 < x.size s) :
    ENNReal.ofReal (x.size s * (1 - x.cost (press x a) s)) ≤ (elen C).eGap (x.mask s) a := by
  let c := x.cost (press x a) s
  have cp : 0 ≤ x.size s * c := mul_nonneg hv.le (x.cost_nonneg ..)
  have cl : c ≤ 1 := x.cost_le_one (press_in x a).2 hs
  rw [← ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (x.size s * c)) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_add (mul_nonneg hv.le (sub_nonneg.mpr cl)) cp, ← mul_add,
    sub_add_cancel, mul_one, coin x a hs hv]
  have e := x.eGap hs hs.compl
  rw [sdiff_compl, inter_self] at e
  refine e.ge.trans (((elen C).eGap_triangle _ (press x a) _).trans (add_le_add ?_ le_rfl))
  rw [press, (elen C).eGap_inf_right _ (x.le_hi hs)]
  exact (elen C).eGap_anti_right _ le_sup_left

variable {D E : Ac} [Abel D] [Abel E] [EMeasured D] [EMeasured E]
  {Y : D} {Z : E}
  {x : Screen ι X} {y : Screen ι Y} {z : Screen ι Z}
  {R : RAM (Sb X)ᵒᵈ (Sb Y)ᵒᵈ (Sb Z)ᵒᵈ}
  {Q : Aperture ι} {T : Tolerance}


private lemma press_rel (split : x.Splits y z R) {a : Sb X} {b : Sb Y} {c : Sb Z}
    (h : R.rel a b c) (hb : y.lo ≤ b) :
    R.rel (press x a) b (press z c) :=
  R.sup_left
    (R.out (R.inf (R.left h inf_le_left) (R.mono split.layer inf_le_right hb le_rfl)) le_sup_left)
    (R.mono split.left le_rfl hb le_sup_right)


lemma bounce (split : x.Splits y z R) (single : x.Single y z R Q T)
    (units : x.u = z.u) {p q w b} (hw : 0 < w) (hb : 0 < b) (thin : b < T.δ * w)
    (hp : Q.packet p w ⊆ interior x.region) (hq : Q.packet q b ⊆ interior y.region)
    (ht : MeasurableSet t) (sub : Q.packet p w + Q.packet q b ⊆ t)
    {a : Sb X} {c : Sb Z}
    (h : R.rel a (y.mask (Q.packet q b)ᶜ) c) :
    ENNReal.ofReal (x.u * volume.real (Q.packet p w) * (1 - T.ε)) ≤
      (elen C).eGap a x.lo + (elen E).eGap (z.mask t) c := by
  let A := Q.packet p w
  let B := Q.packet q b
  let U := Q.packet (p+q) (w+b)
  have ha : MeasurableSet A := (Q.compact_packet ..).measurableSet
  have hc : MeasurableSet Bᶜ := (Q.compact_packet ..).measurableSet.compl
  have hu : MeasurableSet U := (Q.compact_packet ..).measurableSet
  have plus : U ⊆ A + B := by
    rintro _ ⟨_, rfl : _ = p + q, _, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨p+w • r, ⟨_, rfl, _, ⟨_,hr,rfl⟩, rfl⟩,
      q+b • r, ⟨_, rfl, _, ⟨_,hr,rfl⟩, rfl⟩, by dsimp only; rw [add_smul, add_add_add_comm]⟩
  have hz : U ⊆ z.region := by
    rw [Screen.region, split.total]
    exact plus.trans (add_subset_iff.mpr fun _ r _ s =>
      Tile.add (interior_subset (hp r)) (interior_subset (hq s)))
  have price := single p q w b hw hb thin hp hq _ _ _
    (press_in x a) ⟨y.lo_le hc, y.le_hi hc⟩ (press_in z c) (press_rel split h (y.lo_le hc))
    (by simpa only [B, Screen.cost, Length.eGap_self, ENNReal.toReal_zero, zero_div] using T.δ_pos.le)
  have xv : x.size A = x.u * volume.real A := by
    rw [Screen.size, inter_eq_left.mpr (hp.trans interior_subset)]
  have pos : 0 < x.size A := xv.symm ▸ mul_pos x.u_pos (Q.volume_packet_pos _ hw)
  have le : x.size A ≤ z.size U := by
    rw [xv, units, Screen.size, inter_eq_left.mpr hz,
      Q.volume_packet _ hw.le, Q.volume_packet _ (add_nonneg hw.le hb.le)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le
      (le_add_of_nonneg_right hb.le) _) measureReal_nonneg) z.u_pos.le
  rw [← xv]
  refine le_trans ?_ (add_le_add (heads x a ha pos)
    ((tails z c hu (pos.trans_le le)).trans
      ((elen _).eGap_mono_left (z.mono hu ht (plus.trans sub)) _)))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr
    (z.cost_le_one (press_in z c).2 hu))))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ pos.le
  change z.cost _ U ≤ x.cost _ A + T.ε at price
  linarith only [price]

end OAI.NumberTheory.Langlands.LatticeModifications.Hum
