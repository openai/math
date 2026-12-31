module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
public import OAI.NumberTheory.Langlands.EN.EmitterHeat
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.EN.CapAlg
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Finite meter proofs

MT1 sorting, MT3 promotion and MT5 witness.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Direct

open EN Lab ALab

variable {G : Geo finiteKit} {X Y : L} {A C : AL}

lemma sees_push {x : State G X} {r : Em G A} (e : Gate X Y) (v : Y → A) :
    Sees r (push e x) v ↔ Sees r x (v ∘ e) := by
  rw [sees_iff,sees_iff,miss_push]

lemma tensor_floor [Control G] {x : State G X} {r : Em G A}
    {b} (hx : LowAll x b) (hr : Em.c G A b ≤ r) (e : Gate (X.prod A.lab) Y) :
    LowAll (push e (x ⊗ₑ r.state)) b := by
  intro D v
  let Q := labOf (A → D)
  have h : Low A (.id _) r.state b := hr
  exact (sees_push (r := Em.c G D b) e v).mpr
    (((hx Q ⟨fun a t => v (e (a,t)),True.intro⟩).prod h).comp D ⟨fun z => z.1 z.2,True.intro⟩)

def exchange (f : X → A) : Gate (X.prod A.lab) (A.lab.prod X) :=
  (shear A ⟨f,True.intro⟩).symm.trans (.swap X A.lab)

lemma exchange_apply (f : X → A) (c : X.prod A.lab) :
    exchange f c = (c.2 - f c.1, c.1) := by
  rw [sub_eq_add_neg]
  rfl

lemma swap_if {x : State G X} {y : State G A.lab} {f : X → A}
    (h : Emit A ⟨f,True.intro⟩ x y) :
    push (exchange f) (x ⊗ₑ y) = y ⊗ₑ x := by
  unfold Emit at h
  rw [exchange,push_trans]
  conv_lhs => rw [← h]
  rw [push_symm_push,push_swap]

lemma swap_warm {x : State G X} {r : Em G A} {f} (h : Sees r x f) (s) :
    push (exchange f) (warm x s ⊗ₑ warm r.state s) = warm r.state s ⊗ₑ warm x s := by
  rw [← warm_tens,push_warm,swap_if h,warm_tens]

lemma dist_join (x : State G X) (r : Em G A) (f : X → A) :
    dist (joined r x f) (r.state ⊗ₑ x) = miss r x f := by
  rw [joined,push_trans,← push_swap x,dist_push]
  exact displacement_symm ..

lemma sorted [EmCore G] {r s : Em G A} (h : r ≤ s) :
    grade (push (exchange (X := A.lab) (A := A) id) (r.state ⊗ₑ s.state)) = (r.state, s.state) := by
  rw [show exchange (X := A.lab) (A := A) id = (Flag.diff A).coord from
    Gate.ext fun _ => by rw [exchange_apply,Flag.diff_coord_apply]; rfl]
  refine Prod.ext ((Em.state_quot _ (r.pair s)).symm.trans ?_)
    ((Em.state_ker _ (r.pair s)).symm.trans ?_)
  · exact congrArg Em.state (inf_eq_left.mpr h)
  · exact congrArg Em.state (sup_eq_right.mpr h)

lemma split_grade [EmCore G] (r : Em G (A.prod C)) :
    grade (A := A.lab) (B := C.lab) r.state =
      ((r.quot (.split A C)).state, (r.ker (.split A C)).state) := by
  rw [Em.state_quot,Em.state_ker,Flag.quot,Flag.ker,Flag.split_coord,push_refl]

def wheel (f : X → A) (C : AL) : Gate (X.prod (A.prod C).lab) (A.lab.prod (X.prod C.lab)) :=
  (Gate.assoc _ _ _).symm.trans (((exchange f).prod (.refl C.lab)).trans (.assoc ..))

lemma wheel_apply (f : X → A) (C : AL) (c : X.prod (A.prod C).lab) :
    wheel f C c = (c.2.1 - f c.1, c.1, c.2.2) := by
  rw [sub_eq_add_neg]
  rfl

lemma wheel_swap {x : State G X} {q : Em G A} {f} (h : Sees q x f)
    (y : State G C.lab) (s) :
    push (wheel f C) (warm x s ⊗ₑ warm q.state s ⊗ₑ y) =
    warm q.state s ⊗ₑ warm x s ⊗ₑ y := by
  rw [← push_assoc,wheel,push_trans,push_symm_push,push_trans,push_prod,push_refl,
    swap_warm h,push_assoc]

lemma fee_bound (r : Em G A) (y : State G A.lab) {δ} (hd : 0 ≤ δ) :
    cap δ r ≤ cost δ y + fee δ r * dist y r.state := by
  let x := r.state
  have h : dist x 0 ^ 2 - dist y 0 ^ 2 ≤ 2 * dist x 0 * dist x y := by
    have k := dist_triangle x y 0
    nlinarith [sq_nonneg (dist x 0 - dist y 0), mul_nonneg (dist_nonneg (x := x) (y := 0))
      (sub_nonneg.mpr k)]
  have a := mul_le_mul_of_nonneg_left h hd
  have b := (abs_le.mp (abs_lon_sub_le x y)).2
  rw [dist_comm]
  unfold cap cost fee
  linarith

lemma sees_col (x : State G X) (r : Em G A) (f : X → A) :
    Sees r (joined r x f) (fun z => z.1 + f z.2) := by
  change Sees _ (push (exchange f) _) _
  rw [sees_push]
  simp only [Function.comp_def,exchange_apply,sub_add_cancel]
  exact (Sees.self r).snd x

lemma sees_axle (x : State G X) (r : Em G (A.prod C)) (f : X → A) :
    Sees r (push (wheel f C) (x ⊗ₑ r.state))
      (fun z => (z.1, 0) + ((f z.2.1,z.2.2) : A.prod C)) := by
  rw [sees_push]
  refine (congrArg _ (funext fun z => ?_)).mpr ((Sees.self r).snd x)
  rw [Function.comp_apply,wheel_apply]
  exact Prod.ext (sub_add_cancel ..) (zero_add _)

lemma joined_floor [Control G] {x : State G X} {b} (hx : LowAll x b)
    (r : Em G A) (f : X → A) :
    ∃ t, LowAll (joined r x f) t := by
  obtain ⟨a,_,h⟩ := r.capped
  exact ⟨min b a, tensor_floor (fun D v => (hx D v).mono (min_le_left ..))
    (h.low.mono (min_le_right ..)) _⟩

section


lemma d_first (x : State G (X.prod Y)) (u : State G X) (v : State G Y) :
    dist (grade x).1 u ≤ dist x (u ⊗ₑ v) := by
  have h := dist_grade_sq_le x (u ⊗ₑ v)
  rw [grade_tens] at h
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h)

lemma d_last (x : State G (X.prod Y)) (u : State G X) (v : State G Y) :
    dist (grade x).2 v ≤ dist x (u ⊗ₑ v) := by
  have h := dist_grade_sq_le x (u ⊗ₑ v)
  rw [grade_tens] at h
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans h)

lemma keep (x : State G X) (r : Em G A) (f : X → A) {δ} (hd : 0 ≤ δ) :
    cost δ (grade (joined r x f)).1 + cost δ (promote r x f) ≤
    cost δ x + cap δ r := by
  have a := mul_le_mul_of_nonneg_left (norm_sq_grade (joined r x f)) hd
  have b := lon_grade (joined r x f)
  rw [show dist (joined r x f) 0 ^ 2 = dist x 0 ^ 2 + dist r.state 0 ^ 2 by
    rw [joined, dist_push_zero, dist_tens_zero_sq]] at a
  rw [show lon (joined r x f) = lon x + lon r.state by rw [joined,lon_push,lon_tens]] at b
  unfold promote cap cost
  linarith

lemma movement (r : Em G A) (x : State G X) (f : X → A) :
    dist (promote r x f) x ≤ miss r x f :=
  (d_last _ _ _).trans_eq (dist_join x r f)

lemma upgrade (r : Em G A) {x : State G X} {f} {q : Em G A} (h : Sees q x f) :
    dist (promote r x f) x ≤ dist r q := by
  refine (d_last _ q.state x).trans_eq ?_
  rw [← swap_if h]
  exact (dist_push ..).trans (dist_tens_tens_left ..)

lemma small_fee (r : Em G A) (x : State G X) (f : X → A) {δ} (hd : 0 ≤ δ) :
    cost δ (promote r x f) ≤ cost δ x + fee δ r * miss r x f := by
  have a := keep x r f hd
  have b := fee_bound r (grade (joined r x f)).1 hd
  have c := mul_le_mul_of_nonneg_left ((d_first _ _ _).trans_eq (dist_join x r f)) (fee_nonneg hd r)
  linarith

variable [EmCore G]

lemma four {x y : State G A.lab} (he : Emits A x y)
    {r s : Em G A} (h : r ≤ s) :
    dist x s.state ^ 2 + dist y r.state ^ 2 ≤ dist x r.state ^ 2 + dist y s.state ^ 2 := by
  have k := dist_grade_sq_le (push (exchange (X := A.lab) (A := A) id) (x ⊗ₑ y))
    (push (exchange (X := A.lab) (A := A) id) (r.state ⊗ₑ s.state))
  rw [dist_push,dist_tens_sq,sorted h,swap_if he,grade_tens] at k
  rwa [add_comm]

lemma lon_fresh {x : State G A.lab} {r} (h : Sees r x id) :
    lon r.state ≤ lon x := by
  have a := four h (r := Em.c G A 0) (s := Em.c G A 1)
    (emit_anchor G A _ zero_le_one)
  rw [Em.state_c,Em.state_c,anchor_zero,dist_anchor_sq,dist_anchor_sq] at a
  linarith

lemma min_cost {x : State G A.lab} {r} (h : Sees r x id)
    (hr : Em.c G A 0 ≤ r) {δ} (hd : 0 ≤ δ) :
    cap δ r + δ * dist x r.state ^ 2 ≤ cost δ x := by
  have a := four h hr
  rw [Em.state_c,anchor_zero,dist_self] at a
  unfold cap cost
  linarith [lon_fresh h,mul_le_mul_of_nonneg_left a hd]

end

variable [Split G]

lemma at_first (r : Em G A) (x : State G (X.prod Y)) (f : X → A) :
    miss r (grade x).1 f ≤ miss r x (fun a => f a.1) :=
  (splitRetraction_grade G).test_fst x A ⟨f,True.intro⟩ _

lemma last (r : Em G A) (x : State G (X.prod Y)) (g : Y → A) :
    miss r (grade x).2 g ≤ miss r x (fun a => g a.2) :=
  (splitRetraction_grade G).test_snd x A ⟨g,True.intro⟩ _

lemma add_last (r : Em G A) {x : State G (X.prod Y)} {b} (hx : LowAll x b)
    (f : X → A) (g : Y → A) :
    miss r (grade x).2 g ≤ miss r x (fun a => f a.1 + g a.2) := by
  obtain ⟨_,u,hr⟩ := r.capped
  let t := max (u-b) 0
  have ht : 0 ≤ t := le_max_right _ _
  have hu : u ≤ b + t := by linarith [show u-b ≤ t from le_max_left _ _]
  let y := heat (.fst X Y) x t
  have a : Sees (Em.c G A u) y (fun c => f c.1) :=
    ((hx A _).heat_add _ (fun _ _ => congrArg f) ht).mono hu
  have a' : Sees r y (fun c => -f c.1) := (a.mono hr.high).neg
  have k := miss_add r y (fun c => -f c.1) (fun c => f c.1 + g c.2)
  simp_rw [neg_add_cancel_left,a'.zero,zero_add] at k
  have j := last r y g
  rw [grade_heat x ht] at j
  exact (j.trans k).trans (disp_heat ..)

lemma to_last {r : Em G A} {x : State G (X.prod Y)}
    {b} (hx : LowAll x b) (f : X → A) (g : Y → A)
    (h : Sees r x (fun a => f a.1 + g a.2)) :
    Sees r (grade x).2 g :=
  sees_iff.mpr (le_antisymm ((add_last r hx f g).trans_eq h.zero) (miss_nonneg ..))

lemma last_floor {x : State G (X.prod Y)} {b} (hx : LowAll x b) :
    LowAll (grade x).2 b :=
  fun D g => sees_iff.mpr (le_antisymm ((last _ x g).trans_eq (sees_low hx D _).zero)
    (miss_nonneg ..))

lemma promoted [Control G] (r : Em G A) {x : State G X} {b} (hx : LowAll x b) (f : X → A) :
    Sees r (promote r x f) f :=
  let ⟨_,hx⟩ := joined_floor hx r f
  to_last hx id f (sees_col x r f)

lemma improved (r : Em G A) (x : State G X) (f : X → A) :
    Improves (promote r x f) x := by
  intro _ _ _
  refine (last ..).trans_eq ?_
  rw [joined,miss_push]
  exact miss_tens_fst ..

lemma rejoins {r q : Em G A} {x : State G X} {f} (h : Sees q x f)
    (hqr : q ≤ r) :
    Sees q (grade (joined r x f)).1 id := by
  refine sees_iff.mpr (le_antisymm ((at_first ..).trans_eq ?_) (miss_nonneg ..))
  change miss _ (push (exchange f) _) _ = _
  rw [miss_push]
  simp_rw [Function.comp_def,exchange_apply]
  exact ((((Sees.self r).mono hqr).snd x).sub (h.fst _)).zero

lemma new_cost [EmCore G] {r : Em G A} {x : State G X} {f} {q}
    (h : Sees q x f) (hq : Em.c G A 0 ≤ q) (hqr : q ≤ r) {δ} (hd : 0 ≤ δ) :
    cost δ (promote r x f) ≤ cost δ x + (cap δ r - cap δ q) := by
  have a := (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))).trans
    (min_cost (rejoins h hqr) hq hd)
  linarith [keep x r f hd]

variable [EmHeatTheorem] [Control G]

lemma axle_lon {r : Em G (A.prod C)} {y : State G (X.prod C.lab)}
    {b} (hy : LowAll y b) (f : X → A)
    (h : Sees r y (fun a => (f a.1,a.2))) :
    lon (r.ker (.split A C)).state ≤ lon (grade y).2 := by
  refine lon_fresh ((Em.emit_ker_iff _ _ _ _).mpr ?_)
  change Sees r (grade y).2 (fun t => (0,t))
  refine to_last hy (fun x => (f x,0)) _ ?_
  refine (congrArg _ (funext fun a => ?_)).mpr h
  exact Prod.ext (add_zero _) (zero_add _)

omit [Split G] [EmHeatTheorem] [Control G] in
/-- Recovery after two successive gradings. -/
lemma recover {U V D : L} (z : State G (U.prod (V.prod D))) (a : State G U) (x : State G V)
    (d : State G D) {s} (hs : 0 ≤ s)
    (rank : lon z = lon a + lon x + lon d)
    (ker : lon d ≤ lon (grade (grade z).2).2)
    (e : dist (warm a s ⊗ₑ warm x s ⊗ₑ d) z ^ 2 =
      s^2 * G.rate V + s^2 * G.rate U) :
    (grade (grade z).2).1 = x := by
  have h := dist_grade_sq_le (warm a s ⊗ₑ warm x s ⊗ₑ d) z
  rw [e, grade_tens, dist_warm_sq] at h
  have k := dist_grade_sq_le (warm x s ⊗ₑ d) (grade z).2
  rw [grade_tens,dist_warm_sq] at k
  have m : 0 ≤ lon a - lon (grade z).1 + (lon x - lon (grade (grade z).2).1) := by
    linarith [lon_grade z,lon_grade (grade z).2]
  symm
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ?_ (sq_nonneg _)
  linarith [mul_nonneg hs m, sq_nonneg (dist a (grade z).1), sq_nonneg (dist d (grade (grade z).2).2)]

lemma witness_core {r : Em G (A.prod C)} {x : State G X}
    {b} (hx : LowAll x b) (hr : Em.c G _ b ≤ r)
    {f} (h : Sees (r.quot (.split A C)) x f) :
    ∃ y : State G (X.prod C.lab), LowAll y b ∧
      Sees r y (fun a => (f a.1, a.2)) ∧
      ∀ {D : AL} (t : Em G D) (g : X → D),
        miss t y (fun a => g a.1) = miss t x g := by
  let z := push (wheel f C) (x ⊗ₑ r.state)
  have hz : LowAll z b := tensor_floor hx hr _
  have hy := last_floor hz
  have v : Sees r (grade z).2 (fun a => (f a.1,a.2)) :=
    to_last hz (fun d => (d,0)) _ (sees_axle x r f)
  refine ⟨_, hy,v,?_⟩
  obtain ⟨i,j,caps⟩ := r.capped
  have hs := sub_nonneg.mpr caps.le
  have e : (grade (grade z).2).1 = x := by
    refine recover z (r.quot (.split A C)).state x _ hs ?_ (axle_lon hy f v) ?_
    · have u := lon_grade (A := A.lab) (B := C.lab) r.state
      rw [split_grade] at u
      dsimp only [z]
      rw [lon_push,lon_tens]
      linarith
    · rw [← wheel_swap h]
      dsimp only [z]
      rw [dist_push,← Em.heat_fst_split caps le_rfl, dist_tens_sq,
        dist_warm_self_sq, dist_heat_self_sq _ _ hs]
  intro D t g
  apply le_antisymm
  · refine (last ..).trans_eq ?_
    dsimp only [z]
    rw [miss_push]
    exact miss_tens_fst ..
  · exact (congrArg (miss t · g) e.symm).trans_le (at_first ..)

public theorem finiteProof : FiniteAPI G where
  miss_snd_add := add_last
  miss_snd := last
  miss_fst := at_first
  sort_dist := four
  fresh_lon := lon_fresh
  fresh := min_cost
  promote_improves := improved
  promote_sees := promoted
  promote_move := movement
  promote_fee := small_fee
  promote_upgrade_move := upgrade
  promote_cost := new_cost
  witness hx hr q hq f h := by
    rw [split_grade] at hq
    exact witness_core hx hr ((congrArg (Sees · _ _) (Em.ext hq)).mpr h)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Direct

