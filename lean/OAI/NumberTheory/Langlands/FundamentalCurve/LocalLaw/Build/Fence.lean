module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Plane
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.LimitPay

/-!
# Positive-side geometric bound

On two axes `(i,j)`, assume an upper fence on the kernel:
in cost units it lies below `H + zⱼ wⱼ`. We also know
its rank for sufficiently long first axis. By shortening the second
axis and eroding the first we get an image covering statement for
cost cuts `t ← t + H`. It follows, using a long first axis, that the
fee corresponding to the ordinary quote is exactly the expected mean
at any height `c ≥ H`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {F : Family D} {w z : Vec Two} {p : Label D Two} {H : ℝ}
open Family

def sizeMass {I : Type} (q : Label D I) := ∫ d, q.f d ∂vol

structure Fence (F : Family D) (z : Vec Two) (p : Label D Two) (H : ℝ) : Prop where
  distinct : p.i ≠ p.j
  nn : 0 ≤ H
  cut (w : Vec Two) : (F.box w).ker p ≤ (F.cost w z).cut (H + z p.j * w p.j)
  rank (w : Vec Two) (h : H + z p.j * w p.j ≤ z p.i * w p.i) :
    rk ((F.box w).ker p) = w p.j * sizeMass p

omit [MeasurableSpace D] [Setup D] in
theorem upper_shape (p : Label D Two) {r : ℝ} (hr : 0 < r) (a) :
    UpperEvent {x : Two → ℝ | -x p.i + -x p.j / r ≤ a} := by
  constructor
  · apply measurableSet_le _ measurable_const
    fun_prop
  · intro x y k hx
    exact (add_le_add (neg_le_neg (k _))
      (div_le_div_of_nonneg_right (neg_le_neg (k _)) hr.le)).trans hx

theorem rank_shape {r c} (hd : p.i ≠ p.j) (s : (F.box w).Size p r c)
    (h : c + w p.j / r ≤ w p.i) :
    rk ((F.box w).ker p) = w p.j * sizeMass p := by
  rw [s.rk_ker h, show rk (⊤ : (F.box w).L) = _ from F.area w hd,
    mul_div_cancel_left₀ _ (w.pos _).ne']
  rfl

theorem fence_of_size {r c} (hr : 0 < r) (hc : 0 ≤ c)
    (hd : p.i ≠ p.j) (hz : z p.i / r ≤ z p.j)
    (s : ∀ w, (F.box w).Size p r c) :
    Fence F z p (z p.i*c) where
  distinct := hd
  nn := mul_nonneg (z.pos _).le hc

  rank w h := by
    have g : c + w p.j / r ≤ w p.i := by
      apply le_of_mul_le_mul_left _ (z.pos p.i)
      rw [mul_add, show z p.i * (w p.j/r) = z p.i/r * w p.j by ring]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (w.pos _).le)).trans h
    exact rank_shape hd (s w) g
  cut w := by
    refine (s w).shape.trans (cut_le _ ?_ (z.upper _) ?_)
    · exact upper_shape p hr _
    · filter_upwards [(F.box w).ae_mem] with x hx
      intro h
      change -x p.i + -x p.j / r ≤ c + w p.j / r at h
      have k := mul_le_mul_of_nonneg_left h (z.pos p.i).le
      have e (b) : z p.i * (b/r) = z p.i / r * b := by ring
      rw [mul_add,mul_add,e,e] at k
      change -_ ≤ z.linear x
      rw [linear_two hd]
      have lo : -w p.j ≤ x p.j := hx.1 _
      linarith only [k, mul_le_mul_of_nonneg_right hz (show 0 ≤ w p.j + x p.j by linarith)]

/-- If erosion preserves the kernel rank, the erased axis prefix is hit. -/
theorem hit_axis {i : Two} {a : ℝ} {v : Vec Two}
    (E : (F.box w).Erosion (F.box v) i a (w i))

    (k : rk ((F.box w).ker p) = rk ((F.box v).ker p)) :
    ((F.box w).test p).img (E.lift ((F.box v).ker p)) = (F.box w).axis i a := by
  have e : E.lift ((F.box v).ker p) = ((F.box w).test p).pre ((F.box w).axis i a) := by
    rw [E.ker, Box.axis_width,inf_top_eq]
  refine eq_of_le_of_rk_ge (((RMap.gc ..).mpr e.le)) ?_
  rw [rk_img, E.rk_lift, rk_bot]
  have g := rk_mono (inf_le_right
    (a := E.lift ((F.box v).ker p)) (b := ((F.box w).test p).pre ⊥))
  rw [← k]
  unfold Box.ker at *
  linarith only [g]

namespace Fence

variable (h : Fence F z p H)
include h

/-- The first-axis prefix is hit at cost accounting for the whole second axis. -/
theorem hit {a : ℝ} (ha : 0 ≤ a)
    (hw : z p.i*a + z p.j*w p.j + H < z p.i*w p.i) :
    (F.box w).axis p.i a ≤
      ((F.box w).test p).img ((F.cost w z).cut (z p.i*a + z p.j*w p.j + H)) := by
  have d : 0 < w p.i - a :=
    sub_pos.mpr (lt_of_mul_lt_mul_left
      (by linarith [h.nn,mul_pos (z.pos p.j) (w.pos p.j)]) (z.pos p.i).le)
  let v := w.set p.i _ d
  let E := F.erosion (w.agree p.i _ d) a (w p.i) ha le_rfl (w.set_eq ..)
  have ej : v p.j = w p.j := w.agree _ _ d _ h.distinct.symm

  have kv : H + z p.j * v p.j ≤ z p.i * v p.i := by
    rw [ej, show v p.i = _ from w.set_eq ..]
    linarith
  have kw : H + z p.j * w p.j ≤ z p.i * w p.i := by
    linarith [mul_nonneg (z.pos p.i).le ha]
  have k : rk ((F.box w).ker p) = rk ((F.box v).ker p) := by
    rw [h.rank w kw,h.rank v kv,ej]
  refine (hit_axis E k).ge.trans (((F.box w).test p).img_mono ?_)
  let t := z p.i*a + z p.j*w p.j + H
  have b : (F.box v).ker p ≤ (F.cost v z).cut (t - z p.i * a) :=
    (h.cut v).trans ((F.cost v z).mono (by rw [ej]; unfold t; linarith))
  apply (E.mono b).trans
  rw [F.lift_cut]
  refine sup_le inf_le_left ?_
  have r := F.rectangle_level h.distinct w
    (show z p.i*a + z p.j*w p.j ≤ t by unfold t; linarith [h.nn])
  simpa using r


theorem rect_hit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ w p.j)
    (hw : z p.i*a + z p.j*b + H < z p.i*w p.i) :
    (F.box w).axis p.i a ⊓ (F.box w).axis p.j b ≤
      ((F.box w).test p).img ((F.cost w z).cut (z p.i*a + z p.j*b + H)) := by
  let v := w.set p.j b hb
  have ej : v p.j = b := w.set_eq ..
  have ei : v p.i = w p.i := w.agree _ _ hb _ h.distinct
  let E := F.erosion (w.agree p.j b hb) 0 b le_rfl hb' (by rw [sub_zero]; exact ej)
  have g := h.hit (w := v) ha (by rw [ei,ej]; exact hw)
  rw [ej] at g
  let t := z p.i*a + z p.j*b + H
  have k : E.lift ((F.cost v z).cut t) ≤ (F.cost w z).cut t := by
    have q := F.lift_cut E z t
    simp only [mul_zero,sub_zero, Box.axis_zero,sup_bot_eq] at q
    exact q.trans_le inf_le_left
  have m := E.mono g
  rw [E.axis_ne _ h.distinct, E.img p, Box.axis_zero,sup_bot_eq,sup_bot_eq] at m
  exact m.trans (((F.box w).test p).img_mono k)


theorem covers {t} (ht : t + H < z p.i * w p.i) :
    (F.cost w z).cut t ≤ ((F.box w).test p).img ((F.cost w z).cut (t+H)) := by
  refine ((F.cost w z).regular.img _).at_le fun s hs => ?_
  obtain ⟨d,tl,tr⟩ := exists_between (lt_min ht hs)
  obtain ⟨k,m⟩ := lt_min_iff.mp tr
  refine F.level_le h.distinct (show t < d-H by linarith) fun a b ha hb k' g => ?_
  exact (h.rect_hit ha hb k' (by linarith)).trans
    (RMap.img_mono _ ((F.cost w z).mono (by linarith)))

end Fence

/-- Interior rank accounting, also for lower probes where we may not yet
know covering. -/
theorem interior_bill {c m : ℝ} (hc : 0 ≤ c) (hc' : c ≤ m)
    {t} (ht : t ∈ w.middle z p.i m)
    (rkK : rk ((F.box w).ker p) = w p.j * sizeMass p)
    (k : (F.box w).ker p ≤ (F.cost w z).cut (t+c))
    (hd : p.i ≠ p.j) :
    let y := ((F.box w).test p).img ((F.cost w z).cut (t+c))
    let x := (F.cost w z).cut t
    gap y x = F.token w z p.i * (c - z p.i * sizeMass p) + gap x y := by

  have g : t ∈ Box.inside w z p.i 0 := by
    simpa using Vec.inside ht 0 0 (by linarith) (by linarith)
  have a := F.plateau_base w z p.i (Vec.inside ht c 0 (by linarith) hc') g
  rw [add_sub_cancel_left,max_eq_left hc,
    gap_of_le ((F.cost w z).mono (by linarith))] at a
  have b : F.token w z p.i * (z p.i * sizeMass p) = w p.j * sizeMass p := by
    rw [← mul_assoc,F.token_two _ _ hd,div_mul_cancel₀ _ (z.pos _).ne']
  dsimp only
  unfold Box.ker at k rkK
  rw [gap,gap,inf_comm,rk_img, inf_eq_right.mpr k,rkK,rk_bot,mul_sub,b]
  linarith only [a]

namespace Family
variable {I : Type} [Fintype I]

def cash (F : Family D) (w z : Vec I) (p : Label D I) (c) :=
  (F.act w p).img (roll c (F.cost w z)) (F.cost w z)

theorem cash_le {w z : Vec I} {p : Label D I} {c} (hc : 0 ≤ c) :
    F.cash w z p c ≤ roll c (F.cost w z) :=
  (Clip.img_le ..).trans (sup_le le_rfl (le_roll hc _))

theorem pay_cash (F : Family D) (w z : Vec I) (p : Label D I) (c) :
    F.pay w z [p] c = gap (F.cash w z p c) (F.cost w z) := by
  rw [pay,F.acts_prod,List.map_singleton,List.prod_singleton]; rfl

theorem gap_cash {w z : Vec I} {p : Label D I} (c t : ℝ) :
    gap ((F.cash w z p c).cut t) ((F.cost w z).cut t) =
      gap (((F.box w).test p).img ((F.cost w z).cut (t+c))) ((F.cost w z).cut t) := by
  rw [cash,act,Ground.cut_img,Flag.cut_roll,gap_sup_left le_rfl]

end Family


theorem Fence.cash (h : Fence F z p H) {c m} (hc : 0 ≤ c)
    (cm : c ≤ m) (hm : H ≤ m) {t} (ht : t ∈ w.middle z p.i m) :
    gap ((F.cash w z p c).cut t) ((F.cost w z).cut t) =
      F.token w z p.i * (c - z p.i * sizeMass p) +
        gap ((F.cost w z).cut t) (((F.box w).test p).img ((F.cost w z).cut (t+c))) := by
  have lo := ht.1
  rw [rest_two h.distinct] at lo
  have hi := ht.2
  unfold Vec.span at hi
  rw [Family.gap_cash]
  exact interior_bill hc cm ht (h.rank w (by linarith))
    ((h.cut w).trans ((F.cost w z).mono (by linarith))) h.distinct

theorem Fence.quote (h : Fence F z p H) {c} (hc : H ≤ c) :
    F.quote z [p] c = c - z p.i * sizeMass p := by
  obtain ⟨w,-,u,f⟩ := stretch z p.i
  have c0 := h.nn.trans hc
  apply tendsto_nhds_unique ((F.tendsto_pay ..).comp u)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have t := (f.fringe c).mul_const (c-0)
  rw [zero_mul] at t
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [f.margin c] with n hn
  rw [Function.comp_apply,F.pay_cash,Real.norm_eq_abs]
  apply Family.plateau hn le_rfl (by linarith) c0 (Family.cash_le c0) (by simp)

  intro s hs
  have hi := hs.2
  unfold Vec.span at hi
  have e := (h.covers (w := w n) (t := s) (by linarith)).trans
    (((F.box (w n)).test p).img_mono ((F.cost (w n) z).mono (show s+H ≤ s+c by linarith)))
  rw [h.cash c0 le_rfl hc hs, gap_eq_zero.mpr e, add_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
