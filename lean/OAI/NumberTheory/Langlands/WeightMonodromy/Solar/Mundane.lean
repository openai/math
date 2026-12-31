module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Route
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Joint
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Returns

/-!
# Gardens without cost

Ordinary harvest: the terminal right option is literally the usual
seam partner, paying arch loss of just one (native; in `income` units
the loss vanishes) by the Pass hypothesis.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

namespace Mundane

variable {R V : Type} [CommRing R] {A : Row Wires} {O : Office R V}

private def terminal (y : ℝ → Ticket R A) (v S t : ℝ) (i : Index) :=
  (last (i.s * (S*t)) ((y S).up i)).shift (-(i.s/t * (S*v/2)))

variable {y : ℝ → Ticket R A} {v : ℝ}

private theorem post {U S t} (h : Route O y v) (hs : 0 ≤ S) (hu : U ≤ S) (ht : 0 ≤ t) :
    ∀ᶠ i in omega.f, Outpost i U S t (terminal y v S t i) := by
  classical
  filter_upwards [((h.sound hs).good O.base).supported] with i hi
  obtain ⟨w⟩ : Nonempty (O.star.T.Sample i) := inferInstance
  have hi := (hi (O.star.T.tag i w)).2
  simp only [Ticket.play, Port.support_burn] at hi
  intro z hz
  rw [terminal, last, Sheet.support_shift, Sheet.support_shift, Sheet.support_place] at hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨_, ⟨mul_le_mul_of_nonneg_right hu ht, le_rfl⟩, ?_⟩
  rw [add_sub_cancel_left]
  exact i.sites_bound w (hi hw)

private theorem stamp {S} (p : Pass O (y S).up) (v t) :
    ∀ᶠ i in omega.f,
      let r := terminal y v S t i
      Stamp (O.mass * i.b) (peak O.house) r (r.shift (-1)) 1 := by
  filter_upwards [p 1 zero_lt_one (fun _ => 1) (fun _ => zero_lt_one)] with i hi
  let L := i.s * (S*t)
  let c := -(L * logCard (A.Raw i.n)) + -(i.s/t * (S*v/2))
  have h := (hi.place (fun z => pt L 0 + z)).move c
  rw [Sheet.place_shift, Sheet.shift_shift, add_comm (-1)] at h
  dsimp only [terminal, last]
  rw [Sheet.shift_shift, Sheet.shift_shift]
  exact h

variable [SheetAPI]

private theorem boost {S t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (O : Office R V)
    (y : ℝ → Ticket R A) (v) :
    ∀ᶠ i in omega.f, ∀ w,
      Boost (O.star.T.p i w)
        (last (i.s * (S*t)) (((y S).play O.star).up i (O.star.T.tag i w)))
        (O.star.burn (O.star.T.tag i w) ((terminal y v S t i).shift (-1)))
        (i.s/t * (S*v/2 + 0 / O.mass + ε)) := by
  have h : Tendsto (fun i : Index => i.s/t * ε) omega.f atTop :=
    (tendsto_s.atTop_div_const ht).atTop_mul_const he
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with i hi
  intro w
  rw [terminal, Sheet.shift_shift, Port.burn_shift, ← Port.last_burn, zero_div]
  apply Boost.mono ((Boost.refl _ _).move_right (O.star.T.law i w).toLaw _)
  linarith

private theorem sales (P : Port R) (x : Ticket R A) (y : ℝ → Ticket R A) (v u S : ℝ)
    {t} (ht : 0 < t) (i : Index) (w) :
    P.sales t u (x.play P) i w (terminal y v S t i) =
      (t:EReal) * P.price x (y S) ((S-u)*t) i w + ↑(-(S*v/2)) := by
  have hp := i.s_pos
  rw [Port.price, ← income_last, Port.sales, terminal, Port.burn_shift, ← Port.last_burn]
  unfold income earn
  rw [Rev.shift_right (P.T.law i w).toLaw,
    EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.mpr (div_nonneg ht.le hp.le)) (by simp),
    ← EReal.coe_mul,
    show t/i.s * -(i.s/t * (S*v/2)) = -(S*v/2) by field_simp]
  rfl

variable [ThreadAPI]

private theorem upper (hy : Route O y v) {x : Ticket R A} (hx : Sound O x)
    {b} (hb : 0 ≤ b) (xe : x.pt O.star = (y b).pt O.star)
    (u : ℝ) {a ε} (ha : (u/2-b)*v ≤ a) (he : 0 < ε) :
    ∀ᶠ S in atTop, ∀ᶠ t in atTop, ∀ᶠ i in omega.f, ∀ j w,
      (O j).sales t u (x.play _) i w (terminal y v S t i) ≤ ↑(a + ε) := by
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop u,
    eventually_ge_atTop ((u-b)^2 * v / ε + u)] with S hS hu herr
  have d := sub_pos.mpr hu
  filter_upwards [eventually_gt_atTop 0, Office.moment hx (hy.sound hS) O.base d (half_pos he)]
    with t ht hm
  filter_upwards [hm] with i hm
  intro j w
  rw [sales _ _ _ _ _ _ ht]
  refine (add_le_add_left (Office.star_upper d ht hm j w) _).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, Port.energy, xe, hy.scale _ hb hS]
  have err := (div_le_iff₀ he).mp (le_sub_iff_add_le.mpr herr)
  apply le_trans _ (add_le_add_left ha ε)
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le,
    div_le_iff₀ (mul_pos (by norm_num) d)]
  linarith only [err]

theorem mundane : MundaneAPI where
  harvest := by
    intro R V _ O A y v hy p l U ε hl hU he
    have far : (0/2-l)*v ≤ -l*v := le_of_eq (by ring)
    have near : (U/2-l)*v ≤ (U+1)*v/2 := by nlinarith [hy.nonneg]
    have origin : ((U+1)/2-0)*v ≤ (U+1)*v/2 := le_of_eq (by ring)
    filter_upwards [
      upper hy (hy.sound hl.le) hl.le rfl _ far he,
      upper hy (hy.sound hl.le) hl.le rfl _ near he,
      upper hy (Sound.zero O) le_rfl (by rw [Ticket.zero_pt, hy.start]) _ origin he,
      eventually_gt_atTop U] with S f n o hS
    filter_upwards [f, n, o, eventually_gt_atTop 0] with t f n o ht
    have hs := (hl.trans hU).trans hS
    filter_upwards [f, n, o, stamp (p S hs) v t, post hy hs.le hS.le ht.le,
      boost (S := S) ht he O y v] with i f n o stamp post boost
    exact ⟨_, _, stamp, post, boost, f, n, by simpa only [Ticket.zero_play] using o⟩

end Mundane

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
