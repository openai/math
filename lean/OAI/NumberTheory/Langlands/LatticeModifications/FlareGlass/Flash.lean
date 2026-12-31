module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesSnapshot
public import OAI.NumberTheory.Langlands.BTDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Tangential flashes in a through window

Working in a possibly vast window, fix a one-parameter chord,
through all heights, shifting by lowering, with increments of
*constant* length. This is the situation in a tangential family of
cuts at a differentiability point of scalar pressure: the cuts in
this larger zoomed window need not have finite total length any
more, but have finite relative lengths.

The lattice between (some) two steps of that chord has a full shift
action and hence we can do BT calculus there, including spectra.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped ENNReal Ac
open Filter

variable {C : Ac} [Abel C] [EMeasured C] {X : C}

structure FlareGlass (a : Shutter X) where
  mass : ℝ
  nonneg : 0 ≤ mass
  step : ℝ → Sb X
  push {t} (ht : 0 ≤ t) (s) : (a.op t).push (step s) = step (s-t)
  increment {s t} (h : s ≤ t) :
    (elen C).eGap (step t) (step s) = ENNReal.ofReal (mass * (t-s))

namespace FlareGlass

variable {a : Shutter X} (F : FlareGlass a)

lemma mono : Monotone F.step := by
  intro s t h
  simpa [F.push (sub_nonneg.mpr h)] using a.push_le (t-s) (F.step t)

@[ext]
structure Cut (F : FlareGlass a) where
  val : Sb X
  lb : ∃ t, F.step t ≤ val
  ub : ∃ t, val ≤ F.step t

def atCut (t : ℝ) : F.Cut := ⟨_, ⟨t, le_rfl⟩, ⟨t, le_rfl⟩⟩

variable {F}

namespace Cut

instance : PartialOrder F.Cut := PartialOrder.lift val fun _ _ => Cut.ext

lemma val_le {x y : F.Cut} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

lemma val_injective : Function.Injective (@val _ _ _ _ _ F) := fun _ _ => Cut.ext

instance : Lattice F.Cut where
  sup x y := ⟨x.val ⊔ y.val, ⟨_, x.lb.choose_spec.trans le_sup_left⟩, by
    obtain ⟨_, hx⟩ := x.ub
    obtain ⟨_, hy⟩ := y.ub
    exact ⟨_, sup_le (hx.trans (F.mono (le_max_left ..))) (hy.trans (F.mono (le_max_right ..)))⟩⟩
  le_sup_left _ _ := val_le.mp le_sup_left
  le_sup_right _ _ := val_le.mp le_sup_right
  sup_le _ _ _ h k := val_le.mp (sup_le (val_le.mpr h) (val_le.mpr k))
  inf x y := ⟨x.val ⊓ y.val, by
    obtain ⟨_, hx⟩ := x.lb
    obtain ⟨_, hy⟩ := y.lb
    exact ⟨_, le_inf ((F.mono (min_le_left ..)).trans hx) ((F.mono (min_le_right ..)).trans hy)⟩,
    ⟨_, inf_le_left.trans x.ub.choose_spec⟩⟩
  inf_le_left _ _ := val_le.mp inf_le_left
  inf_le_right _ _ := val_le.mp inf_le_right
  le_inf _ _ _ h k := val_le.mp (le_inf (val_le.mpr h) (val_le.mpr k))

@[simp]
lemma val_sup (x y : F.Cut) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp]
lemma val_inf (x y : F.Cut) : (x ⊓ y).val = x.val ⊓ y.val := rfl

lemma eGap_lt (x y : F.Cut) : (elen C).eGap x.val y.val < ⊤ := by
  obtain ⟨s, hs⟩ := y.lb
  obtain ⟨t, ht⟩ := x.ub
  apply ((elen C).eGap_anti_right _ hs).trans_lt
  apply ((elen C).eGap_mono_left (ht.trans (F.mono (le_max_left t s))) _).trans_lt
  rw [F.increment (le_max_right _ _)]
  exact ENNReal.ofReal_lt_top

variable {x y z : F.Cut}

def g (x y : F.Cut) := ((elen C).eGap x.val y.val).toReal

private lemma chain (h : x ≤ y) (k : y ≤ z) : g z y + g y x = g z x := by
  unfold g
  rw [← ENNReal.toReal_add (eGap_lt ..).ne (eGap_lt ..).ne,
    Length.eGap_chain _ (val_le.mpr k) (val_le.mpr h)]

private lemma denote (x y : F.Cut) : g (x ⊔ y) y = g x y := by
  unfold g
  rw [val_sup, Length.eGap_sup_left _ _ le_rfl]

private lemma observe (x y : F.Cut) : g x (x ⊓ y) = g x y := by
  unfold g
  rw [val_inf, inf_comm, Length.eGap_inf_right _ _ le_rfl]

def r (x : F.Cut) := g x (F.atCut 0) - g (F.atCut 0) x

private lemma balance (h : x ≤ y) : r y - r x = g y x := by
  let o := F.atCut 0
  have eq {z u} (hu : z ≤ u) (ho : z ≤ o) : r u = g u z - g o z := by
    unfold r
    have e := chain (le_inf hu ho) inf_le_left
    have e' := chain (le_inf hu ho) inf_le_right
    rw [← e, ← e', add_sub_add_right_eq_sub, observe,
      inf_comm, observe]
  rw [eq (inf_le_left.trans h) inf_le_right, eq inf_le_left inf_le_right,
    sub_sub_sub_cancel_right, ← chain inf_le_left h, add_sub_cancel_right]

instance : Ranked F.Cut where
  rk := r
  rk_strictMono x y h := by
    rw [← sub_pos, balance h.le, g]
    exact ENNReal.toReal_pos (fun he =>
      h.not_ge (val_le.mp ((elen_faithful C).eGap_eq_zero.mp he))) (eGap_lt ..).ne
  rk_sup_add_rk_inf x y := by
    have hx := balance (x := x ⊓ y) inf_le_left
    have hy := balance (y := x ⊔ y) le_sup_right
    rw [observe] at hx
    rw [denote] at hy
    linarith

lemma gap_eq (x y : F.Cut) : gap x y = ((elen C).eGap x.val y.val).toReal :=
  (balance inf_le_left).trans (observe x y)

lemma ofReal_gap (x y : F.Cut) : ENNReal.ofReal (gap x y) = (elen C).eGap x.val y.val := by
  rw [gap_eq, ENNReal.ofReal_toReal (eGap_lt ..).ne]

end Cut

lemma at_mono (F : FlareGlass a) : Monotone F.atCut :=
  fun _ _ h => Cut.val_le.mp (F.mono h)

lemma rk_at_sub {s t} (h : s ≤ t) :
    rk (F.atCut t) - rk (F.atCut s) = F.mass * (t-s) := by
  apply (Cut.balance (F.at_mono h)).trans
  change ((elen C).eGap (F.step t) (F.step s)).toReal = _
  rw [F.increment h,
    ENNReal.toReal_ofReal (mul_nonneg F.nonneg (sub_nonneg.mpr h))]

lemma rk_at (t) : rk (F.atCut t) = F.mass * t := by
  have h : rk (F.atCut 0) = 0 := sub_self _
  rcases le_total 0 t with ht | ht
  · simpa [h] using rk_at_sub (F := F) ht
  · have e := rk_at_sub (F := F) ht
    linarith

def down (t : ℝ) (x : F.Cut) : F.Cut :=
  ⟨(a.op t).push x.val, by
    obtain ⟨s, hs⟩ := x.lb
    rcases le_total 0 t with ht | ht
    · exact ⟨_, (F.push ht s).symm.le.trans ((a.op t).push_mono hs)⟩
    · rw [a.nonpos ht, Mor.aid_push]
      exact ⟨s, hs⟩,
   ⟨_, (a.push_le ..).trans x.ub.choose_spec⟩⟩

variable {x y : F.Cut} {t : ℝ}

@[simp] lemma down_val : (down t x).val = (a.op t).push x.val := rfl

lemma down_at (ht : 0 ≤ t) (s : ℝ) : down t (F.atCut s) = F.atCut (s-t) := Cut.ext (F.push ht _)

lemma down_zero (x : F.Cut) : down 0 x = x :=
  Cut.ext (by rw [down_val, a.nonpos le_rfl, Mor.aid_push])

lemma down_add {s} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : F.Cut) :
    down (s+t) x = down s (down t x) :=
  Cut.ext (by rw [down_val, a.add hs ht, Mor.seq_push]; rfl)

lemma down_mono (t : ℝ) : Monotone (down t : F.Cut → F.Cut) :=
  fun _ _ h => Cut.val_le.mp ((a.op t).push_mono (Cut.val_le.mpr h))

lemma rk_down (ht : 0 ≤ t) (x : F.Cut) : rk (down t x) = rk x - F.mass * t := by
  have h {x y : F.Cut} (h : x ≤ y) :
      rk (down t y) - rk (down t x) ≤ rk y - rk x := by
    have g : gap (down t y) (down t x) ≤ gap y x := by
      rw [← ENNReal.ofReal_le_ofReal_iff (gap_nonneg ..), Cut.ofReal_gap, Cut.ofReal_gap]
      exact (elen C).eGap_push ..
    simpa only [gap, inf_eq_right.mpr h, inf_eq_right.mpr (down_mono t h)] using g
  obtain ⟨l, hl⟩ := x.lb
  obtain ⟨u, hu⟩ := x.ub
  have h₁ := h (show F.atCut l ≤ x from hl)
  have h₂ := h (show x ≤ F.atCut u from hu)
  rw [down_at ht, rk_at, rk_at] at h₁ h₂
  linarith

lemma gap_down (ht : 0 ≤ t) (x y : F.Cut) : gap (down t x) (down t y) = gap x y := by
  have e : down t (x ⊔ y) = down t x ⊔ down t y := Cut.ext (Mor.push_sup ..)
  rw [gap_eq, ← e, rk_down ht, rk_down ht, sub_sub_sub_cancel_right, gap_eq]

lemma down_le_down (ht : 0 ≤ t) : down t x ≤ down t y ↔ x ≤ y := by
  rw [← gap_nonpos, gap_down ht, gap_nonpos]

lemma down_inj (ht : 0 ≤ t) : down t x = down t y ↔ x = y :=
  ⟨fun h => le_antisymm ((down_le_down ht).mp h.le) ((down_le_down ht).mp h.ge), congrArg _⟩

lemma down_onto (ht : 0 ≤ t) : Function.Surjective (down t : F.Cut → F.Cut) := by
  intro x
  obtain ⟨l, hl⟩ := x.lb
  obtain ⟨u, hu⟩ := x.ub
  let Z := F.step (u+t) ⊓ (a.op t).pull x.val
  have b : F.step l ≤ Z := le_inf
    (hl.trans <| hu.trans <| F.mono (le_add_of_nonneg_right ht))
    (Mor.push_le_iff.mp ((a.push_le ..).trans hl))
  refine ⟨⟨Z, ⟨_, b⟩, ⟨_, inf_le_left⟩⟩, Cut.ext ?_⟩
  change (a.op t).push (_ ⊓ _) = _
  rw [Mor.push_inf_pull, F.push ht, add_sub_cancel_right, inf_eq_right.mpr hu]

def lift (x : F.Cut) (t : ℝ) : F.Cut :=
  (down_onto (le_max_right t 0) (down (max t 0 - t) x)).choose

lemma down_lift {s} (hs : 0 ≤ s) (hst : t ≤ s) (x : F.Cut) :
    down s (lift x t) = down (s-t) x := by
  let p := max t 0
  have hp : 0 ≤ p := le_max_right ..
  have hsp : 0 ≤ s - p := sub_nonneg.mpr (max_le hst hs)
  have h : down p (lift x t) = down (p-t) x :=
    (down_onto hp _).choose_spec
  conv_lhs => rw [← sub_add_cancel s p, down_add hsp hp, h,
    ← down_add hsp (sub_nonneg.mpr (le_max_left ..)), sub_add_sub_cancel]

lemma lift_zero (x : F.Cut) : lift x 0 = x := by
  simpa [down_zero] using down_lift le_rfl le_rfl x

lemma lift_add (x : F.Cut) (s t : ℝ) : lift (lift x s) t = lift x (s+t) := by
  let u := max (max t 0) (s+t)
  have hu : 0 ≤ u := le_trans (le_max_right ..) (le_max_left ..)
  have ht : t ≤ u := le_trans (le_max_left ..) (le_max_left ..)
  have hs : s+t ≤ u := le_max_right ..
  rw [← down_inj hu, down_lift hu ht, down_lift (sub_nonneg.mpr ht) (le_sub_iff_add_le.mpr hs),
    down_lift hu hs]
  rw [sub_sub, add_comm]

lemma lift_mono {s} (h : x ≤ y) (g : s ≤ t) : lift x s ≤ lift y t := by
  have ht := le_max_left t 0
  have hp := le_max_right t 0
  rw [← down_le_down hp, down_lift hp ht, down_lift hp (g.trans ht),
    ← sub_add_sub_cancel (max t 0) t s, down_add (sub_nonneg.mpr ht) (sub_nonneg.mpr g)]
  exact down_mono _ ((Cut.val_le.mp (a.push_le ..)).trans h)

lemma lift_at (u t : ℝ) : lift (F.atCut u) t = F.atCut (u+t) := by
  have ht := le_max_left t 0
  have hp := le_max_right t 0
  rw [← down_inj hp, down_lift hp ht, down_at hp, down_at (sub_nonneg.mpr ht)]
  congr 1; ring

open MeasureTheory in
instance : BT F.Cut where
  mass := F.mass
  mass_nonneg := F.nonneg
  shift := lift
  shift_zero := lift_zero
  shift_shift := lift_add
  shift_mono := lift_mono
  rk_shift x t := by
    have e := congrArg rk (down_lift (le_max_right t 0) (le_max_left t 0) x)
    rw [rk_down (le_max_right ..), rk_down (sub_nonneg.mpr (le_max_left ..))] at e
    linarith
  integrable_gap x y := by
    obtain ⟨l, hl⟩ := x.lb
    obtain ⟨u, hu⟩ := y.ub
    rw [← Set.Icc_union_Ici_eq_Ici (le_max_right (u-l) 0), integrableOn_union]
    refine ⟨AntitoneOn.integrableOn_isCompact isCompact_Icc (fun _ _ _ _ h =>
      gap_anti_right (lift_mono le_rfl h) _),
      integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ici⟩
    symm
    apply gap_eq_zero.mpr
    have : u-l ≤ t := le_trans (le_max_left ..) ht
    calc
      _ ≤ F.atCut u := hu
      _ ≤ F.atCut (l+t) := F.at_mono (by linarith)
      _ = _ := (lift_at l t).symm
      _ ≤ _ := lift_mono hl le_rfl

lemma shift_at (u t : ℝ) : shift (F.atCut u) t = F.atCut (u+t) := lift_at u t

lemma shift_nonpos (ht : t ≤ 0) (x : F.Cut) :
    (shift x t).val = (a.op (-t)).push x.val := by
  have h := down_lift le_rfl ht x
  rw [down_zero, zero_sub] at h
  exact congrArg Cut.val h

theorem isScalarBound (x y : F.Cut) : IsScalarBound x y := by
  obtain ⟨l, l₁⟩ := x.lb
  obtain ⟨m, l₂⟩ := x.ub
  obtain ⟨p, u₁⟩ := y.lb
  obtain ⟨q, u₂⟩ := y.ub
  refine ⟨max (m-p) (q-l), ?_, ?_⟩
  · apply (shift_mono (show x ≤ F.atCut m from l₂) le_rfl).trans
    rw [shift_at]
    exact (F.at_mono (show _ ≤ p by linarith [le_max_left (m-p) (q-l)])).trans u₁
  · apply le_trans _ (shift_mono (show F.atCut l ≤ x from l₁) le_rfl)
    rw [shift_at]
    exact (show y ≤ F.atCut q from u₂).trans
      (F.at_mono (by linarith [le_max_right (m-p) (q-l)]))

instance [ELengthComplete C] : RankCC F.Cut := by
  let := Ranked.metricSpace F.Cut
  constructor
  intro x y
  rw [← completeSpace_coe_iff_isComplete]
  have ed (u v : Set.Icc x y) :
      edist u v = (elen C).sbEDist u.val.val v.val.val := by
    rw [edist_dist]
    change ENNReal.ofReal (gap u.val v.val + gap v.val u.val) = _
    rw [ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..), Cut.ofReal_gap, Cut.ofReal_gap]
    rfl
  apply EMetric.complete_of_cauchySeq_tendsto
  simp only [EMetric.cauchySeq_iff, EMetric.tendsto_atTop, ed]
  intro u hu
  obtain ⟨s, hs⟩ := ELengthComplete.complete X (fun i => (u i).val.val) hu
  let z := s ⊓ y.val ⊔ x.val
  have zx : x.val ≤ z := le_sup_right
  have zy : z ≤ y.val :=
    sup_le inf_le_right (Cut.val_le.mpr ((u 0).prop.1.trans (u 0).prop.2))
  refine ⟨⟨⟨z, ⟨_, x.lb.choose_spec.trans zx⟩, ⟨_, zy.trans y.ub.choose_spec⟩⟩, zx, zy⟩,
    fun ε he => ?_⟩
  obtain ⟨n, hn⟩ := hs ε he
  refine ⟨n, fun i hi => ?_⟩
  have h := ((elen C).sbEDist_sup _ _ x.val).trans_lt
    (((elen C).sbEDist_inf _ _ y.val).trans_lt (hn i hi))
  rwa [inf_eq_left.mpr (Cut.val_le.mpr (u i).prop.2),
    sup_eq_left.mpr (Cut.val_le.mpr (u i).prop.1)] at h

end FlareGlass

end OAI.NumberTheory.Langlands.LatticeModifications

