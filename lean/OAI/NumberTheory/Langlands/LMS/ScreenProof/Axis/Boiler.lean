module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis.PathWarm
public import OAI.NumberTheory.Langlands.LMS.LimitAPI
public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.LMS.Solar.FlowProof
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Constructing rebased heads

Pointed ultralimit, with tightness via order-interval estimates on flow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {A B : Row C}

section
variable {P T : LMS C} {k : ℝ} {q : P.Section}

lemma resize_center (f : Resize q k T) (hq : P.Centered (q A)) {x : P A}
    (hx : P.Centered x) : T.Centered (f x) := by
  rw [Centered, ← f.map_mul, f.dist_zero, f.dist_zero, q.mul, mul_pow,
    hx.dist_mul_sq_left hq]
  ring

lemma resize_pure [P.Pure] (f : Resize q k T) (hq : ∀ A, P.Centered (q A)) :
    T.Pure := by
  constructor
  intro A y e
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [f.rk_eq, (hq A).rk_eq, sub_zero] at e
  exact resize_center f (hq A) (Pure.centered x ((mul_eq_zero.mp e).resolve_left f.pos.ne'))

lemma resize_dilate [P.Cone] [T.Cone] (f : Resize (S := P) 0 k T) (x : P A)
    {t : ℝ} (ht : 0 ≤ t) : f (dilate t x) = dilate t (f x) := by
  have pair (x y : P A) : pairing (f x) (f y) = k^2 * pairing x y := by
    rw [pairing, pairing, f.dist_zero, f.dist_zero, f.dist_eq, Section.zero_apply]
    ring
  apply eq_of_pairing_eq
  intro z
  obtain ⟨y, rfl⟩ := f.surjective z
  rw [pair, pairing_dilate _ _ ht, pairing_dilate _ _ ht, pair]
  ring

end

variable {I : Type} {n : I → ℝ} {S : Stage C n}
  (D : Axis S) (p : RefSite I) [JTheory.{0}]

lemma heat_act (e : A.Iso B) (x : S.sys p A) (t) :
    D.heat p ((S.sys p).act e x) t = (S.sys p).act e (D.heat p x t) := by
  unfold heat
  rw [← (S.sun p).flowLaws.act, D.act]

lemma heat_sum (h : A.Same B) (x : S.sys p A) (y : S.sys p B) (t) :
    D.heat p ((S.sys p).sum h x y) t = (S.sys p).sum h (D.heat p x t) (D.heat p y t) := by
  unfold heat
  rw [D.sum, (S.sun p).flowLaws.sum]

lemma heat_mul (x : S.sys p A) (y : S.sys p B) (t) :
    D.heat p ((S.sys p).mul x y) t = (S.sys p).mul (D.heat p x t) (D.heat p y t) := by
  unfold heat
  rw [D.mul, (S.sun p).flowLaws.mul]

lemma heat_mono [BT.AptAPI.{0}] {x y : S.sys p A} (h : x ≤ y) (t) :
    D.heat p x t ≤ D.heat p y t := by
  have := BTMetric.rankCC (S.sys p A)
  have : OrderClosedTopology (S.sys p A) := BTMetric.orderClosedTopology _
  exact le_of_tendsto_of_tendsto' ((S.sun p).arr ..) ((S.sun p).arr ..)
    (fun _ => BT.interp_mono h le_rfl _)

lemma heat_centered {x : S.sys p A} (hx : (S.sys p).Centered x) (t) :
    (S.sys p).Centered (D.heat p x t) := by
  refine ((S.sys p).isClosed_centered A).mem_of_tendsto ((S.sun p).arr ..)
    (.of_forall fun _ => hx.interp ?_ _)
  exact ((S.sun p).centered_iff _).mpr ((D.centered A).dilate _)

lemma heat_shift [BT.AptAPI.{0}] (x : S.sys p A) (c t) :
    D.heat p (shift x c) t = shift (D.heat p x t) c := by
  have := BTMetric.rankCC (S.sys p A)
  have lim : Tendsto (fun s => (1 - max t 0 / s) * c) atTop (𝓝 c) := by
    have := (tendsto_const_nhds (x := max t 0)).div_atTop tendsto_id
    simpa using (this.const_sub 1).mul_const c
  refine tendsto_nhds_unique ((S.sun p).arr ..)
    (((BTMetric.continuous_shift.tendsto _).comp
      (((S.sun p).arr (D A) x t).prodMk_nhds lim)).congr' ?_)
  filter_upwards [eventually_gt_atTop (max t 0)] with s hs
  have h := le_max_right t 0
  have pos := h.trans_lt hs
  simpa only [Function.comp_apply, shift_zero, mul_zero, add_zero] using
    (BT.interp_shift_shift x (S.sun p (dilate s (D A))) (div_nonneg h pos.le)
      ((div_le_one pos).mpr hs.le) c 0).symm

omit [JTheory] in
lemma heat_run (x : S.sys p A) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    D.heat p (D.heat p x s) t = D.heat p x (s+t) :=
  Tits.ray_ray _ _ hs ht

omit [JTheory] in
lemma heat_dist (x y : S.sys p A) (t) :
    dist (D.heat p x t) (D.heat p y t) ≤ dist x y :=
  Tits.ray_dist_le ..

omit [JTheory] in
/-- Distance is eventually antitone, so converges before passing to any ultralimit. -/
lemma heat_lim (x y : S.sys p A) (a b : ℝ) :
    ∃ l, Tendsto (fun t => dist (D.heat p x (t+a)) (D.heat p y (t+b))) atTop (𝓝 l) := by
  let c := max (-a) (-b)
  let f (t) := dist (D.heat p x (t+a)) (D.heat p y (t+b))
  let g (t) := f (max c t)
  have anti {s t} (hs : c ≤ s) (h : s ≤ t) : f t ≤ f s := by
    have ha := (le_max_left _ _).trans hs
    have hb := (le_max_right _ _).trans hs
    have key := D.heat_dist p (D.heat p x (s+a)) (D.heat p y (s+b)) (t-s)
    rw [D.heat_run p x (by linarith) (sub_nonneg.mpr h),
      D.heat_run p y (by linarith) (sub_nonneg.mpr h),
      show s+a+(t-s)=t+a by ring, show s+b+(t-s)=t+b by ring] at key
    exact key
  have gn : Antitone g := fun _ _ h => anti (le_max_left ..) (max_le_max le_rfl h)
  have gb : BddBelow (Set.range g) := by
    use 0
    rintro _ ⟨_, rfl⟩
    exact dist_nonneg
  refine ⟨_, (tendsto_atTop_ciInf gn gb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop c] with t ht
  exact congrArg f (max_eq_right ht)

/-- Heating zero gives the section to rebase at. -/
def seat (t : ℝ) : (S.sys p).Section where
  val _ := D.heat p 0 t
  act e := by rw [← D.heat_act, LMS.act_zero]
  sum h := by rw [← D.heat_sum, LMS.sum_zero_zero]
  mul A B := by rw [← D.heat_mul, LMS.mul_zero_zero]

lemma seat_centered (t : ℝ) (A) : (S.sys p).Centered (D.seat p t A) :=
  D.heat_centered p (LMS.centered_zero ..) t

variable [BT.AptAPI.{0}]

lemma tail {T : LMS C} {q : (S.sys p).Section} (r : Resize q 1 T)
    (x y : S.sys p A) (t : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    tail₂ (r (D.heat p x t)) (r (D.heat p y t)) b ≤ tail₂ x y b := by
  let f (x : S.sys p A) := r (D.heat p x t)
  have up (z w) (h : z ≤ shift w b) : f z ≤ shift (f w) b := by
    have := (r.le_iff ..).mpr (D.heat_mono p h t)
    rwa [D.heat_shift, r.map_shift, one_mul] at this
  have h : tail₂ (f x) (f (chop x y b)) b = 0 :=
    tail₂_eq_zero.mpr ⟨up _ _ (le_shift_iff.mpr (le_chop ..)), up _ _ (chop_le _ _ hb)⟩
  have tri := tail₂_triangle (f x) (f (chop x y b)) (f y) b 0
  rw [h, zero_add, add_zero, tail₂_zero, ← BTMetric.dist_eq_d₂] at tri
  refine tri.trans ?_
  rw [← dist_chop_self _ _ hb]
  dsimp only [f]
  rw [r.dist_eq, one_mul]
  exact D.heat_dist ..

structure Boiler where
  head : ℕ → LMS C
  r (i : ℕ) : Resize (D.seat p i) 1 (head i)
  L : LMS C
  lim : Limit UFrame.omega.ultra head L
  center {A : Row C} {x : ∀ i, head i A} {X} : (lim.row A).Strong x X →
    (∀ i, (head i).Centered (x i)) → L.Centered X
  pure : (∀ i, (head i).Pure) → L.Pure

namespace Boiler

variable {D p} (F : Boiler D p)

def seq (x : S.sys p A) (a : ℝ) (i : ℕ) :=
  F.r i (D.heat p x (i+a))

omit [BT.AptAPI] in
lemma zero_seq (A) (i) : F.seq (0 : S.sys p A) 0 i = 0 := by
  rw [seq, add_zero]
  exact (F.r i).map_center A

omit [BT.AptAPI] [JTheory] in
private lemma top : Tendsto (fun i : ℕ => (i : ℝ)) UFrame.omega.f atTop :=
  tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop

lemma tame (x : S.sys p A) (a) : BT.Tame UFrame.omega.ultra (F.seq x a) := by
  let c := max 0 (-a)
  let y := D.heat p x (c+a)
  let z := D.heat p (0 : S.sys p A) c
  have later : ∀ᶠ i in UFrame.omega.f,
      F.seq x a i = F.r i (D.heat p y (i-c)) ∧
        0 = F.r i (D.heat p z (i-c)) := by
    filter_upwards [top.eventually (eventually_ge_atTop c)] with i hi
    have hc : 0 ≤ c := le_max_left ..
    have ha : 0 ≤ c+a := neg_le_iff_add_nonneg.mp (le_max_right ..)
    dsimp only [y, z]
    rw [D.heat_run p x ha (sub_nonneg.mpr hi), D.heat_run p _ hc (sub_nonneg.mpr hi),
      show c+a+(i-c)=i+a by ring, show c+((i : ℝ)-c) = i by ring]
    exact ⟨rfl, ((F.r i).map_center A).symm⟩
  constructor
  · refine ⟨dist y z, ?_⟩
    filter_upwards [later] with i hi
    rw [hi.1, hi.2, (F.r i).dist_eq, one_mul]
    exact D.heat_dist ..
  · intro ε hε
    obtain ⟨b, hb, h⟩ := ((eventually_ge_atTop 0).and
      ((tendsto_tail₂ y z).eventually (gt_mem_nhds hε))).exists
    refine ⟨b, hb, ?_⟩
    filter_upwards [later] with i hi
    rw [hi.1, hi.2]
    exact (D.tail p (F.r i) y z _ hb).trans_lt h

def w (x : S.sys p A) (a : ℝ) : F.L A :=
  (((F.lim.row A).rep_iff _).mpr (F.tame x a).bounded).choose

lemma strong (x : S.sys p A) (a : ℝ) :
    (F.lim.row A).Strong (F.seq x a) (F.w x a) :=
  ⟨(((F.lim.row A).rep_iff _).mpr (F.tame x a).bounded).choose_spec, F.tame x a⟩

lemma centered {x : S.sys p A} (hx : (S.sys p).Centered x) (a) :
    F.L.Centered (F.w x a) :=
  F.center (F.strong ..) fun i => resize_center (F.r i) (D.seat_centered ..)
    (D.heat_centered p hx _)

lemma dist_w (x y : S.sys p A) (a b) :
    Tendsto (fun t => dist (D.heat p x (t+a)) (D.heat p y (t+b))) atTop
      (𝓝 (dist (F.w x a) (F.w y b))) := by
  obtain ⟨l, hl⟩ := D.heat_lim p x y a b
  have e := tendsto_nhds_unique ((F.strong x a).tendsto_dist (F.strong y b))
    ((hl.comp top).congr (fun i => by rw [seq, seq, (F.r i).dist_eq, one_mul]; rfl))
  rwa [e]

lemma zero (A) : F.w (0 : S.sys p A) 0 = 0 := by
  apply (F.strong ..).rep.unique
  rw [show F.seq (0 : S.sys p A) 0 = _ from funext (F.zero_seq A)]
  exact (F.lim.row A).rep_zero

lemma shift_eq (x : S.sys p A) (a c) : F.w (shift x c) a = shift (F.w x a) c := by
  refine (F.strong ..).rep.unique
    (((F.lim.row A).rep_shift (F.strong x a).rep c).congr (.of_forall fun i => ?_))
  rw [seq, seq, D.heat_shift, (F.r i).map_shift, one_mul]

lemma act (e : A.Iso B) (x : S.sys p A) (a) :
    F.w ((S.sys p).act e x) a = F.L.act e (F.w x a) := by
  refine (F.strong ..).rep.unique
    ((F.lim.rep_act (F.strong x a).rep e).congr (.of_forall fun i => ?_))
  rw [seq, seq, D.heat_act, (F.r i).map_act]

lemma sum (h : A.Same B) (x : S.sys p A) (y : S.sys p B) (a) :
    F.w ((S.sys p).sum h x y) a = F.L.sum h (F.w x a) (F.w y a) := by
  refine (F.strong ..).rep.unique
    ((F.lim.rep_sum (F.strong x a).rep (F.strong y a).rep h).congr (.of_forall fun i => ?_))
  rw [seq, seq, seq, D.heat_sum, (F.r i).map_sum]

lemma mul (x : S.sys p A) (y : S.sys p B) (a) :
    F.w ((S.sys p).mul x y) a = F.L.mul (F.w x a) (F.w y a) := by
  refine (F.strong ..).rep.unique
    ((F.lim.rep_mul (F.strong x a).rep (F.strong y a).rep).congr (.of_forall fun i => ?_))
  rw [seq, seq, seq, D.heat_mul, (F.r i).map_mul]

omit [BT.AptAPI] in
lemma pure_gen (F : Boiler D .gen) : F.L.Pure := by
  have : (S.sys .gen).Pure := inferInstanceAs S.G.Pure
  exact F.pure fun i => resize_pure (F.r i) (D.seat_centered _ _)

end Boiler
end OAI.NumberTheory.Langlands.LMS.ScreenProof.Axis
