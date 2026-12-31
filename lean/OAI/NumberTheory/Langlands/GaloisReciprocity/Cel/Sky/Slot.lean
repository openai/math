module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Geometry
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic

/-! Slot algebra. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {S : RankPP Mat} {d : ℝ}

namespace Slots
variable {cut : Profile K → S.pred Mat.one} (h : Slots d cut) {f g : Profile K}
include h

lemma mono : Monotone cut :=
  fun _ _ hfg => sup_eq_right.mp (by rw [← h.sup, sup_eq_right.mpr hfg])

lemma len (hf : f.mass ≤ d) : d * rk (cut f) = f.mass :=
  (h.size _).trans (min_eq_right hf)

lemma inf (hd : 0 < d) (hf : (f ⊔ g).mass ≤ d) :
    cut (f ⊓ g) = cut f ⊓ cut g := by
  refine eq_of_le_of_rk_ge (le_inf (h.mono inf_le_left) (h.mono inf_le_right))
    ((mul_le_mul_iff_of_pos_left hd).mp ?_)
  have lf := h.len ((Profile.mass_le_mass le_sup_left).trans hf)
  have lg := h.len ((Profile.mass_le_mass le_sup_right).trans hf)
  rw [h.len ((Profile.mass_le_mass ((inf_le_left (b := g)).trans le_sup_left)).trans hf)]
  have lb := h.len hf
  rw [h.sup] at lb
  linear_combination d * (rk_sup_add_rk_inf (cut f) (cut g)) - lb + lf + lg
    - (Profile.mass_sup_add_mass_inf f g)

lemma continuous (hd : 0 < d) : Continuous cut := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨_, inv_nonneg.mpr hd.le⟩) ?_).continuous
  intro f g
  change _ ≤ d⁻¹ * _
  rw [← div_eq_inv_mul, le_div_iff₀ hd, mul_comm, dist_eq_rdist, rdist_eq, ← h.sup]
  have hl : cut (f ⊓ g) ≤ cut f ⊓ cut g :=
    le_inf (h.mono inf_le_left) (h.mono inf_le_right)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (rk_mono hl) _) hd.le) ?_
  rw [mul_sub, S.rk_eq, S.rk_eq, h.size, h.size]
  rcases le_total d (f ⊓ g).mass with h'|h'
  · rw [min_eq_left h']
    exact (sub_nonpos.mpr (min_le_left ..)).trans dist_nonneg
  rw [Profile.dist_eq_mass_sup_sub_inf, min_eq_right h']
  exact sub_le_sub (min_le_right ..) le_rfl

end Slots

variable (V : S.Window) {X Y : S.pred Mat.one}

lemma bonus_split (h : overlap V X Y = 0)
    {x x' y y'} (hx : x ≤ X) (hx' : x' ≤ X) (hy : y ≤ Y) (hy' : y' ≤ Y) :
    V.bonus (x ⊔ y) (x' ⊔ y') = V.bonus x x' + V.bonus y y' := by
  have zero {a b} (ha : a ≤ V.sp X) (hb : b ≤ V.sp Y) : rk (a ⊓ b) = 0 :=
    le_antisymm ((rk_mono (inf_le_inf ha hb)).trans_eq h) (V.dst.rk_nonneg _)
  have size {a b} (ha : a ≤ V.sp X) (hb : b ≤ V.sp Y) :
      V.dst.len (a ⊔ b) = V.dst.len a + V.dst.len b := by
    change rk (a ⊔ b) = rk a + rk b
    simpa only [zero ha hb, add_zero] using rk_sup_add_rk_inf a b
  have split {a b} (ha : a ≤ X) (hb : b ≤ Y) : V.sp (a ⊔ b) = V.sp a ⊔ V.sp b := by
    rw [← V.bonus_zero_iff_sup]
    refine le_antisymm (sub_nonpos.mpr ?_) (V.bonus_nonneg ..)
    exact le_trans (zero (V.mono ha) (V.mono hb)).le (V.dst.rk_nonneg _)
  simp only [V.bonus_sup]
  have a := sup_le hx hx'
  have b := sup_le hy hy'
  rw [sup_sup_sup_comm, split a b, size (V.mono a) (V.mono b),
    split hx hy, split hx' hy', sup_sup_sup_comm (V.sp x),
    size (sup_le (V.mono hx) (V.mono hx')) (sup_le (V.mono hy) (V.mono hy'))]
  abel

namespace Lens
variable {l : Label K C} {e A I} (L : Lens l e A I) {f g : Profile K}

lemma cut_size (hf : Fits e A I f) : L.d * rk (L.cut f) = f.mass :=
  L.slots.len (hf.mass_le.trans L.room.le)

lemma fee_eq {H} (hH : 0 ≤ H) (hf : Fits e A I f) (hg : Fits e A I g) :
    L.fee H f g = L.d * overlap (L.V H) (L.cut f) (L.cut g) - H * (f ⊓ g).mass := by
  unfold fee RankPP.Window.bonus overlap
  rw [← L.slots.inf L.pos ((hf.sup hg).mass_le.trans L.room.le),
    (L.V H).len, L.scale _ hH, mul_sub, mul_left_comm L.d H]
  rw [← L.cut_size (hf.mono inf_le_left)]
  rfl

lemma continuous_fee (H) : Continuous (Function.uncurry (L.fee H)) := by
  let := RankMetric.topologicalLattice (L.S.pred Mat.one)
  let := RankMetric.topologicalLattice ((L.V H).dst.pred Mat.one)
  have ha := (L.slots.continuous L.pos).comp
    (continuous_fst (X := Profile K) (Y := Profile K))
  have hb := (L.slots.continuous L.pos).comp
    (continuous_snd (X := Profile K) (Y := Profile K))
  have hs := (L.V H).continuous (X := Mat.one)
  exact continuous_const.mul
    ((continuous_rk.comp ((hs.comp ha).inf (hs.comp hb))).sub
      (continuous_rk.comp (hs.comp (ha.inf hb))))

end Lens
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
