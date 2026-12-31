module

public import OAI.NumberTheory.Langlands.TensionAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Send
import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Clash
import OAI.NumberTheory.Langlands.ERealIntegral
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Lens pressure for pure reaction

Final integration: budget covers reaction bills (measuring
twisted edges) and lens mismatch.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Arith Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {k : Seat R K}
  {S : Static} {b : MountOp S R} {F : Surface K S}
  {D : LowDeck k b F} {A : Alphabet} {T : Frame (b.r.tile A).gen}
  {L X Y : Shape K} {P : k.Peeler}
  {x : (F.slot L).Cut A} {B : k.Ink T.bundle} {r : (F.slot X).Flag A} {w : ℝ}


private theorem jitter_int (d : Shot) (r : (F.slot X).Flag A) (s : (F.slot Y).Flag A)
    {m : ℝ} (hr : r.InRange 0 m) (hs : s.InRange 0 m) :
    IntegrableOn (jitter F d r s) (Set.Ioc 0 m) ∧
      ∫ t in Set.Ioc 0 m, jitter F d r s t =
        d.area X Y * ((F.left d X Y).flag r).d1 ((F.right d X Y).flag s) / 2 := by
  constructor
  · have i := Score.integrable_rdist_ge ((F.left d X Y).flag r).l2.l1
      ((F.right d X Y).flag s).l2.l1
    exact ((i.const_mul _).div_const _).integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, Score.d1_eq_integral,
      ← integral_const_mul, ← integral_div]
    · rfl
    · intro t ht
      unfold jitter
      rcases le_or_gt t 0 with h | h
      · simp [hr.ge_eq_top h, hs.ge_eq_top h]
      · have g : m < t := not_le.mp (fun le => ht ⟨h, le⟩)
        simp [hr.ge_eq_bot g, hs.ge_eq_bot g]

private theorem bound {a b d e m : ℝ} {u : EReal} (hd : ↑d ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hm : 0 ≤ m) (hu : 0 ≤ u) :
    (ENNReal.ofReal ((a+b)*d + a*(e+a*m)) : EReal) ≤
      ↑(a*e : ℝ) + ↑(a+b : ℝ) * u + ↑(a*(a+b)*m : ℝ) := by
  let z := ↑(a*e : ℝ) + ↑(a+b : ℝ) * u + ↑(a*(a+b)*m : ℝ)
  have z0 : 0 ≤ z := by
    have hab := add_nonneg ha hb
    exact add_nonneg (add_nonneg (EReal.coe_nonneg.mpr (mul_nonneg ha he))
      (mul_nonneg (EReal.coe_nonneg.mpr hab) hu))
      (EReal.coe_nonneg.mpr (mul_nonneg (mul_nonneg ha hab) hm))
  change _ ≤ z
  rw [← EReal.coe_toENNReal z0, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← EReal.real_coe_toENNReal]
  apply EReal.toENNReal_le_toENNReal
  calc
    _ ≤ ↑(a*e + (a+b)*d + a*(a+b)*m : ℝ) :=
      EReal.coe_le_coe_iff.mpr (by linarith [mul_nonneg (mul_nonneg ha hb) hm])
    _ ≤ z := by
      rw [EReal.coe_add, EReal.coe_add, EReal.coe_mul _ d]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd
        (EReal.coe_nonneg.mpr (add_nonneg ha hb)))) le_rfl

namespace Session

variable [NeutralTensor R] (a : D.Session T P x B) (hr : D.Replies T L B X r)
include a hr

private theorem gate {ι : Type} [Fintype ι] (d : ι → Shot) (Y : ι → Shape K)
    (h : Shot.Star d X Y) (s : ∀ i, (F.slot (Y i)).Flag A)
    (hs : ∀ i, D.Replies T L B (Y i) (s i)) (g : ℝ → EReal)
    (hg : ∀ t, g t ≤ D.edgeBill T (r.ge t) + ↑(∑ i, jitter F (d i) r (s i) t : ℝ)) :
    eIntegral (volume.restrict (Set.Ioc 0 L.thick.moment)) g ≤ D.rateCap T x X := by
  have le := (a.reaction hr).budget
  rw [twist_rank T, mul_one] at le
  unfold eIntegral
  rw [sub_eq_add_neg]
  refine le_trans (add_le_of_nonpos_right (EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _))) ?_
  refine (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_trans ?_ le)).trans ?_
  swap
  · exact bound a.cash (Side.high.mass_nonneg _) (Side.high.mass_nonneg _)
      X.energy_nonneg (Side.low.mass_nonneg _) a.wood_nonneg
  · refine lintegral_mono fun t => ?_
    rw [a.at_edge hr]
    exact EReal.toENNReal_le_toENNReal ((hg t).trans (add_le_add le_rfl
      (a.jitter_clash hr d Y h s hs t)))

theorem tension : D.Tension T x B X r where
  send low _ _ _ h u := a.send hr low h u
  bill := a.gate hr (ι := Empty) Empty.elim Empty.elim
    ⟨by simp, by simp [Function.Injective]⟩ (fun i => i.elim) (by simp) _ (by simp)
  mismatch d Y h s hs := by
    have q (i) := jitter_int (d i) r (s i) hr.range (hs i).range
    have qi (i) : Integrable _ _ := (q i).1
    rw [Finset.sum_div, ← Finset.sum_congr rfl (fun i _ => (q i).2),
      ← integral_finsetSum _ (fun i _ => qi i), ← eIntegral_coe
        (integrable_finsetSum _ fun i _ => qi i)]
    exact a.gate hr d Y h s hs _ fun _ =>
      le_add_of_nonneg_left (a.edge_nonneg hr.payload.regular _)

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity Seat

public theorem tension_proof [RawAPI] [ResponseAPI] : TensionAPI where
  law hk _ hp he hs hl hd hex _ _ hn ha := by
    have c := SideDeck.Coil.mk (RawAPI.laws hk) hs hl hd hex hn ha
    exact {
      charges reg _ _ d Y h := c.charges (hd.regular reg) d Y h
      tension drive same _ hr :=
        (SideDeck.Session.mk c drive same (ResponseAPI.signal hk hp he drive)).tension hr
    }

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
