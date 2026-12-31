module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Coil
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Clash bound on mismatch at a level

At level t the two reactions have the same rank on the lens by
uniformity and the lens marginal rule. Count area times half distance,
i.e., the raw gap of right modulo left.

Compute in one fixed duration (tall), wide width. This gap compares
to the specialization premium comparing the rise cut and the full
slot on the left: the right reaction sits in the rise, the left reaction
almost contains the intersection of rise with that slot.
Thus clash (height slack for this comparison) covers the sum of these
gaps up to vanishing error as width goes to infinity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Arith Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {k : Seat R K}
  {S : Static} {b : MountOp S R} {F : Surface K S}
  {D : LowDeck k b F} {A : Alphabet} {T : Frame (b.r.tile A).gen}
  {L X Y : Shape K} {P : k.Peeler}
  {x : (F.slot L).Cut A} {B : k.Ink T.bundle} {r : (F.slot X).Flag A} {w : ℝ}

open scoped Topology

private theorem premium_transfer {C : R.Bundle} {p} (st : k.Station p) (m : ℝ)
    (u v x y : k.Ecut C w) (hy : y ≤ u) :
    rk (k.sp C w p (-m) 0 v ⊓ k.sp C w p (-m) 0 y) -
        rk (k.sp C w p (-m) 0 x ⊓ k.sp C w p (-m) 0 y)
      ≤ k.premium p m u v + width (-m) 0 * gap (u ⊓ v) x := by
  let f := k.sp C w p (-m) 0
  have mono : Monotone f := st.sp_mono ..
  calc
    _ ≤ gap (f v ⊓ f y) (f x) := by
      exact sub_le_sub le_rfl (rk_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    _ ≤ gap (f u ⊓ f v) (f x) :=
      gap_mono_left (le_inf (inf_le_right.trans (mono hy)) inf_le_left) _
    _ ≤ _ := by
      refine (gap_triangle _ (f (u ⊓ v)) _).trans (add_le_add ?_ (st.gap_sp ..))
      rw [gap, inf_eq_right.mpr (le_inf (mono inf_le_left) (mono inf_le_right))]
      exact le_rfl

/-- Mismatch cost at a level. -/
def jitter (F : Surface K S) {X Y : Shape K} (d : Shot)
    (r : (F.slot X).Flag A) (s : (F.slot Y).Flag A) (t : ℝ) : ℝ :=
  d.area X Y * rdist ((F.left d X Y).cut (r.ge t)) ((F.right d X Y).cut (s.ge t)) / 2

theorem jitter_nonneg (d : Shot) (s : (F.slot Y).Flag A) (t : ℝ) :
    0 ≤ jitter F d r s t :=
  div_nonneg (mul_nonneg (d.area_nonneg X Y) (rdist_nonneg ..)) (by norm_num)

namespace Session

variable (a : D.Session T P x B) (hr : D.Replies T L B X r)
include a hr

section

variable {d : Shot} {s : (F.slot Y).Flag A}

theorem jitter_eq (h : d.On X Y) (hs : D.Replies T L B Y s) (t : ℝ) :
    jitter F d r s t =
      F.hit d (⊤ : (F.slot X).Cut A) (s.ge t) - F.hit d (r.ge t) (s.ge t) := by
  have eq : d.area X Y * rk ((F.left d X Y).cut (r.ge t)) =
      d.area X Y * rk ((F.right d X Y).cut (s.ge t)) := by
    rw [a.lens.area_left h, a.lens.area_right h, d.contact_congr (a.occ_ge hr t) .rfl,
      d.contact_congr .rfl (a.occ_ge hs t), d.contact_smul_left, d.contact_smul_right]
  unfold jitter Surface.hit rdist gap
  rw [Beam.cut_top, top_inf_eq, inf_comm ((F.right d X Y).cut _)]
  linear_combination eq / 2

private theorem jitter_one (h : d.On X Y) (hs : D.Replies T L B Y s) (t : ℝ) :
    ∀ᶠ m in atTop, ∀ᶠ w in atTop,
      jitter F d r s t -
        width (-m) 0 * gap (k.rise T.bundle B t w ⊓ k.slot T.bundle w X.thick)
          (k.react T.bundle B X.thick t w)
      ≤ k.premium (C := b.r.tile A) d.p m (k.rise T.bundle B t w) (k.slot T.bundle w X.thick) := by
  by_cases g : d.Aims X Y
  swap
  · refine .of_forall fun m => .of_forall fun w => sub_le_iff_le_add.mpr ?_
    rw [jitter, a.laws.unlit h g, zero_mul, zero_div]
    exact add_nonneg ((a.station h).premium_nonneg ..)
      (mul_nonneg (show 0 ≤ width (-m) 0 from le_max_right _ _) (gap_nonneg ..))
  obtain ⟨w₀, h₀⟩ := (g.eventually_wide (k := k) (s := .low)).exists
  filter_upwards [h₀] with m set
  filter_upwards [eventually_ge_atTop w₀, eventually_gt_atTop L.thick.mass] with w hw l
  have e := set.enlarge hw le_rfl
  rw [sub_le_iff_le_add, a.jitter_eq hr h hs, a.exp.honest e, a.exp.honest e]
  unfold sp
  rw [a.deck.read_top e.broad_left, a.lift hr t e.broad_left, a.lift hs t e.broad_right]
  exact premium_transfer (C := b.r.tile A) (a.station h) m _ _ _ _
    ((a.reaction hs).le_rise l e.broad_right t)

end

omit a hr in
private theorem sub_two {s b u v : EReal} (hb : b ≠ ⊤) (hu : u ≠ ⊥) (hv : v ≠ ⊥)
    (h : u + v + s ≤ b) : s ≤ b - u - v := by
  have e : b - (u + v) = b - u - v := by
    rw [sub_eq_add_neg, EReal.neg_add (.inl hu) (.inr hv)]
    simp only [sub_eq_add_neg, add_assoc]
  rw [← e, EReal.le_sub_iff_add_le (.inl (EReal.add_ne_bot_iff.mpr ⟨hu,hv⟩)) (.inr hb), add_comm]
  exact h

theorem jitter_clash {ι : Type} [Fintype ι] (d : ι → Shot) (Y : ι → Shape K)
    (h : Shot.Star d X Y) (s : ∀ i, (F.slot (Y i)).Flag A)
    (hs : ∀ i, D.Replies T L B (Y i) (s i)) (t : ℝ) :
    ↑(∑ i, jitter F (d i) r (s i) t : ℝ) ≤
      liminf (fun w => k.clash T.bundle w (k.rise T.bundle B t w) (k.slot T.bundle w X.thick)) atTop := by
  obtain ⟨m, hm⟩ := (eventually_all.mpr
    fun i => a.jitter_one hr (h.on i) (hs i) t).exists
  let e (w : ℝ) (i : ι) :=
    jitter F (d i) r (s i) t -
        width (-m) 0 * gap (k.rise T.bundle B t w ⊓ k.slot T.bundle w X.thick)
          (k.react T.bundle B X.thick t w)
  have lim : Tendsto (fun w => (↑(∑ i, e w i : ℝ) : EReal)) atTop
      (𝓝 ↑(∑ i, jitter F (d i) r (s i) t : ℝ)) := by
    refine continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun i _ => ?_)
    nth_rw 1 [← sub_zero (jitter F (d i) r (s i) t)]
    rw [← mul_zero (width (-m) 0)]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ((a.reaction hr).tendsto_gap t))
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_all.mpr hm, eventually_gt_atTop L.thick.mass,
    eventually_gt_atTop X.thick.mass] with w he l hw
  refine sub_two (EReal.add_ne_top (a.signal.rise_fin l t) ?_)
    (ht_ne_floor _) (ht_ne_floor _) (a.pays h m _ _ (e w) he)
  rw [a.laws.slot _ a.neutral _ hr.payload.regular hw]
  exact EReal.coe_ne_top _

end Session
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
