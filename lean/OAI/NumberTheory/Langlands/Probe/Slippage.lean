module

public import OAI.NumberTheory.Langlands.Probe.Forecast
public import OAI.NumberTheory.Langlands.Probe.Relay
public import OAI.NumberTheory.Langlands.Probe.TraceAt
public import OAI.NumberTheory.Langlands.Price.RelationAPI
public import OAI.NumberTheory.Langlands.Price.BrodyAPI
import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.PolyHolo
import OAI.NumberTheory.Langlands.Euler.Degree
import Mathlib.Algebra.BigOperators.Field
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Phase comparison from mesh surveys
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory DG Filter Topology

variable {ι : Type} [Fintype ι]

/-- Total adjacent gap loss. Vanishes near a real boundary between the
two addresses x and x+1 if they straddle the spot. -/
def adjacent (d : ι → ℕ) (z : ι → ℂ) (x : ι → ℤ) : ℝ :=
  left d z (realInt x) + right d z (realInt (x+1))

lemma trace_adjacent (d : ι → ℕ) {z : ι → ℂ} (hz : z ∈ upper) :
    ∃ s : Set ℝ, s.Countable ∧ ∀ r ∉ s, ∃ x,
      Tendsto (fun w => adjacent d (traceAt z 0 w) x) (𝓝[Price.uhp] (r : ℂ)) (𝓝 0) := by
  let f (p : ι × ℤ) := (-(z p.1).re - p.2) / (z p.1).im
  refine ⟨Set.range f, Set.countable_range f, fun r hr => ?_⟩
  let x := fun i => ⌊spot z (r+0) i⌋
  have l (i) : realInt x i < spot z (r+0) i := by
    change (x i : ℝ) < _
    refine lt_of_le_of_ne (Int.floor_le _) (fun h => hr ⟨(i,x i),?_⟩)
    dsimp [f]
    rw [h, div_eq_iff (hz i).ne']
    unfold spot; ring
  have r' (i) : spot z (r+0) i < realInt (x+1) i := by
    simpa only [realInt,Pi.add_apply,Pi.one_apply,Int.cast_add,Int.cast_one]
      using Int.lt_floor_add_one (spot z (r+0) i)

  exact ⟨x, by simpa only [adjacent, add_zero] using (trace_left d hz l).add (trace_right d r')⟩

lemma propagate_adjacent {C D : TriCat.{0}}
    (d : ι → ℕ) {z : ι → ℂ} (hz : z ∈ upper)
    {V : ℂ → Price C} {W : ℂ → Price D}
    {cond : ℂ → Prop} {goal : ℂ → ℝ → Prop}
    (p : Price.Propagation V W cond goal)
    (v : Price.HoloOn V Price.uhp) (w : Price.HoloOn W Price.uhp)
    (base : ∀ t ∈ Price.uhp, (V t).Complete ∧ (W t).Complete ∧ cond t)
    {a : ℝ}
    (bounds : ∀ t ∈ Price.uhp, ∀ x b, a + adjacent d (traceAt z 0 t) x < b → goal t b) :
    goal Complex.I a := by
  have i : Complex.I ∈ Price.uhp := by show 0 < Complex.I.im; simp
  refine p.halfPlane v w ⟨_,i,base _ i⟩
    ⟨a + (dim d + dim d : ℝ) + 1, fun t ht => bounds _ ht 0 _ ?_⟩ ?_ _ i
  · have h := traceAt_upper hz 0 ht
    exact lt_add_of_le_of_pos (add_le_add le_rfl
      (add_le_add (left_le _ h _) (right_le _ h _))) one_pos
  · obtain ⟨s,c,j⟩ := trace_adjacent d hz
    refine ⟨s,c,fun r hr b l => ?_⟩
    obtain ⟨x,lim⟩ := j r hr
    filter_upwards [self_mem_nhdsWithin, lim.eventually (gt_mem_nhds (sub_pos.mpr l))] with t ht bnd
    exact bounds _ ht x _ (lt_sub_iff_add_lt'.mp bnd)


section
variable {d : ι → ℕ}
  {C D A B : TriCat.{0}} {Γ : (ι → ℤ) → C ⥤ A}
  {Δ : (ι → ℤ) → D ⥤ B} {P : Price A} {Q : Price B}
  {V : (ι → ℂ) → Price C} {W : (ι → ℂ) → Price D}

lemma Banner.linearPath (h : Banner d Γ P V) (x v : ι → ℂ) {s : Set ℂ}
    (g : Set.MapsTo (fun w => x + w • v) s upper) :
    Price.IsPolyOn (fun w => V (x + w • v)) s (dim d) := by
  choose q b _ eval using h.charge
  refine ⟨(fun X => Euler.line (-x) (-v) (q X)), ?_, ?_, ?_⟩
  · exact h.continuousOn.comp (by fun_prop) g
  · intro w hw X
    dsimp only at eval
    rw [eval X _ (g hw), Euler.eval_line, smul_neg, neg_add]
  · exact fun X => (Euler.natDegree_line_le ..).trans (total_le_dim d (b X))

lemma Banner.holo_trace (h : Banner d Γ P V) {z} (hz : z ∈ upper) :
    Price.HoloOn (fun w => V (traceAt z 0 w)) Price.uhp :=
  (h.linearPath _ _ (fun _ hw => traceAt_upper hz 0 hw)).holoOn

omit [Fintype ι] in
lemma traceAt_slide (z : ι → ℂ) (s : ι → ℝ) (w : ℂ) :
    traceAt (slide z s) 0 w = slide (traceAt z 0 w) s := by
  ext i; simp [traceAt, slide, spot]; ring


/-- The finite-width analogue of Relay. -/
structure Thread (Γ : (ι → ℤ) → C ⥤ A) (Δ : (ι → ℤ) → D ⥤ B)
    (P : Price A) (Q : Price B) (F : C ⥤ D) (a b : ℝ) : Prop where
  ge {x X p} : P.Ge p ((Γ x).obj X) → Q.Ge (p-a) ((Δ x).obj (F.obj X))
  low {x X p} : P.Low p ((Γ x).obj X) → Q.Low (p+b) ((Δ x).obj (F.obj X))
  mass (x) : ∃ K : ℝ, 0 < K ∧ ∀ X, Q.mass ((Δ x).obj (F.obj X)) ≤ K * P.mass ((Γ x).obj X)

namespace Thread
lemma ge_mono (P : Price C) {p q X} (h : P.Ge p X) (e : q ≤ p) : P.Ge q X :=
  fun _ k => h (k.trans_le e)

variable {F : C ⥤ D} {a b : ℝ} {r : TollRate} {s : ι → ℝ}
  (h : Thread Γ Δ P Q F a b) (v : Survey d Γ P V s) (g : Forecast d Δ Q W r)
  {z w : ι → ℂ} (hz : z ∈ upper) (hw : w ∈ upper)
include h v g hz hw

lemma ge_bound {c} (x : ι → ℤ)
    (l : a + (left d w (realInt x) + right d (slide z (-s)) (realInt (x+1))) ≤ c)
    {X p} (e : (V z).Ge p X) : (W w).Ge (p-c) (F.obj X) := by
  have m := (v.issue hz)
  refine ge_mono (W w) ((g.redeem hw).ge (p := p-c + left d w (realInt x)) x
    (fun j hj => ge_mono Q (h.ge (m.ge x hj e)) (by linarith))) (by linarith)


lemma low_bound {c} (x : ι → ℤ)
    (l : b + (left d (slide z s) (realInt x) + right d w (realInt (x+1))) ≤ c) :
    (V z).SendsLow (W w) F c := by
  intro p X e
  refine (W w).low_mono ((g.redeem hw).low (p := p+c - right d w (realInt (x+1))) (x+1)
    (fun j hj => Q.low_mono (h.low ((v.issue hz).low (x+1) hj e)) ?_)) (by linarith)
  rw [add_sub_cancel_right]; linarith

lemma bounded : (V z).MapBounded (W w) F where
  phase := ⟨max _ _,fun _ _ => ge_bound h v g hz hw 0 (le_max_left ..),
    h.low_bound v g hz hw 0 (le_max_right ..)⟩
  mass := by
    choose K kpos kh using h.mass
    choose L lpos lh using v.eval_mass hz
    obtain ⟨M,mpos,mh⟩ := g.recover_mass hw 0
    obtain ⟨N,nh⟩ := ((box_finite d 0).image (fun x => K x * L x)).bddAbove
    have npos : 0 ≤ N := (mul_pos (kpos 0) (lpos 0)).le.trans
      (nh ⟨_, zero_mem_box_zero d,rfl⟩)
    refine ⟨M*N, fun X => ?_⟩
    rw [mul_assoc]
    have e := (V z).mass_nonneg X
    refine mh _ _ (mul_nonneg npos e) (fun x hx => (kh x X).trans ?_)
    refine (mul_le_mul_of_nonneg_left (lh x X) (kpos x).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (nh ⟨_,hx,rfl⟩) e

end Thread

end

namespace Thread

variable [Price.RelationAPI] {d : ι → ℕ}
  {C D : DGCat.{0}} [Stable C] [Stable D]
  {A B : TriCat.{0}}
  {Γ : (ι → ℤ) → C.triCat ⥤ A} {Δ : (ι → ℤ) → D.triCat ⥤ B}
  {P : Price A} {Q : Price B} {F : Enh C D}
  {V : (ι → ℂ) → Price C.triCat} {W : (ι → ℂ) → Price D.triCat}
  {r : TollRate} {s : ι → ℝ} {a b : ℝ}
  (h : Thread Γ Δ P Q F.h a b)
  (v : Survey d Γ P V s) (g : Forecast d Δ Q W r)
  {z : ι → ℂ} (hz : z ∈ upper)

include h v g hz

lemma high_shifted :
    (V z).SendsHigh (W (slide z (-s))) F.h a := by
  let w := slide z (-s)
  have hw : w ∈ upper := slide_upper hz _
  change (V z).SendsHigh (W w) F.h a
  rw [← traceAt_zero w, ← traceAt_zero z]
  refine propagate_adjacent d hw (Price.RelationAPI.high _ _ F)
    (v.holo_trace hz) (g.holo_trace hw)
    (fun t ht => ⟨v.complete _, g.complete _,
      h.bounded v g (traceAt_upper hz _ ht) (traceAt_upper hw _ ht)⟩) ?_
  intro t ht x c l p X e
  have eq := (traceAt_slide z (-s) t).symm
  change _ = traceAt w 0 t at eq
  exact h.ge_bound v g (traceAt_upper hz _ ht) (traceAt_upper hw _ ht)
    (c := a + adjacent d (traceAt w 0 t) x)
    x (by rw [eq]; exact le_rfl) ((V _).high_ge e) (sub_lt_sub_left l _)

lemma low_shifted :
    (V z).SendsLow (W (slide z s)) F.h b := by
  let w := slide z s
  have hw : w ∈ upper := slide_upper hz _
  change (V z).SendsLow (W w) F.h b
  rw [← traceAt_zero w, ← traceAt_zero z]
  refine propagate_adjacent d hw (Price.RelationAPI.low _ _ F)
    (v.holo_trace hz) (g.holo_trace hw)
    (fun t ht => ⟨v.complete _, g.complete _,
      h.bounded v g (traceAt_upper hz _ ht) (traceAt_upper hw _ ht)⟩) ?_
  intro t ht x c l
  apply h.low_bound v g (traceAt_upper hz _ ht) (traceAt_upper hw _ ht) x
  rw [← traceAt_slide]
  exact l.le


omit v g hz in
/-- Sharp mesh comparison. -/
lemma reached (v : Survey d Γ P V 0) (g : Forecast d Δ Q W r) (hz : z ∈ upper) :
    Reached (V z) (W z) F.h a b where
  high x := by simpa only [neg_zero, slide_zero] using h.high_shifted v g hz x
  low x := by simpa only [slide_zero] using h.low_shifted v g hz x
  mass := (h.bounded v g hz hz).mass

/-- Less sharp comparison when the survey has slack. -/
lemma reached_disp {ε : ℝ}
    (l : (W (slide z (-s))).Disp (W z) ε)
    (r : (W (slide z s)).Disp (W z) ε) :
    Reached (V z) (W z) F.h (a+ε) (b+ε) where
  high x := by rw [← sub_sub]; exact l.high (h.high_shifted v g hz x)
  low x := by rw [← add_assoc]; exact r.low (h.low_shifted v g hz x)
  mass := (h.bounded v g hz hz).mass

end Thread
end OAI.NumberTheory.Langlands.Probe

/-!
# Cost of motion and of coarse-mesh comparison
-/


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory DG

variable {ι : Type} [Fintype ι] (d : ι → ℕ)

/-- Motion charge-bound metric (Brody cost). -/
def motion (z w : ι → ℂ) : ℝ :=
  ∑ i, Price.brody (dim d) * ‖w i - z i‖ / min (z i).im (w i).im

lemma motion_self (z : ι → ℂ) : motion d z z = 0 := by simp [motion]

lemma continuousAt_motion {z w : ι → ℂ} (hz : z ∈ upper) (hw : w ∈ upper) :
    ContinuousAt (fun p => motion d p.1 p.2) (z,w) := by
  unfold motion
  fun_prop (disch := exact (lt_min (hz _) (hw _)).ne')

variable [Price.Brody]

lemma close_motion {C : TriCat.{0}} (V : (ι → ℂ) → Price C)
    (p : ∀ x v, Set.MapsTo (fun t : ℂ => x + t • v) Price.uhp upper →
      Price.IsPolyOn (fun t => V (x+t • v)) Price.uhp (dim d))
    {z w} (hz : z ∈ upper) (hw : w ∈ upper) :
    (V z).Close (V w) (motion d z w) := by
  classical
  let atSet (s : Finset ι) (i) := if i ∈ s then w i else z i
  suffices h : ∀ s, (V z).Close (V (atSet s)) (∑ i ∈ s,
      Price.brody (dim d) * ‖w i - z i‖ / min (z i).im (w i).im) by
    simpa only [atSet, Finset.mem_univ, ↓reduceIte, motion] using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simpa only [atSet, Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
      using Price.Close.refl (V z)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm]
    apply ih.trans
    let x (j) := if j = i then 0 else atSet s j
    let v (j) : ℂ := if j = i then 1 else 0
    have path : Set.MapsTo (fun t : ℂ => x + t • v) Price.uhp upper := by
      intro t ht j
      simp only [Pi.add_apply,Pi.smul_apply,x,v,smul_eq_mul,atSet]
      split
      · rw [mul_one,zero_add]; exact ht
      · rw [mul_zero,add_zero]; split
        · exact hw _
        · exact hz _
    have h := (Price.Brody.bound _).halfPlane (p x v path) (hz i) (hw i)
    rw [show atSet s = x + z i • v by
      funext j; obtain rfl | ne := eq_or_ne j i <;> simp [atSet, x, v, *],
      show atSet (insert i s) = x + w i • v by
      funext j; obtain rfl | ne := eq_or_ne j i <;> simp [atSet, x, v, *]]
    exact h


variable {d} {A C : TriCat.{0}} {P : Price A} {V : (ι → ℂ) → Price C}
  {z w : ι → ℂ}

lemma Banner.close {Γ : (ι → ℤ) → C ⥤ A}
    (h : Banner d Γ P V) (hz : z ∈ upper) (hw : w ∈ upper) :
    (V z).Close (V w) (motion d z w) :=
  close_motion d V (fun x v => h.linearPath x v) hz hw

lemma View.close {Γ : (ι → ℚ) → C ⥤ A}
    (h : View d Γ P V) (hz : z ∈ upper) (hw : w ∈ upper) :
    (V z).Close (V w) (motion d z w) :=
  close_motion d V (fun x v => h.linearPath x v) hz hw

variable (d)

/-- Phase slack for mesh accuracy, also for matching to another mesh. -/
def slippage (z : ι → ℂ) : ℝ :=
  ∑ i, (Price.brody (dim d) + d i) * drift d i / (z i).im

omit [Price.Brody] [Fintype ι] in
lemma drift_pos (i : ι) : 0 < drift d i := by unfold drift; positivity

lemma slippage_nonneg (hz : z ∈ upper) : 0 ≤ slippage d z := by
  have b : 0 ≤ Price.brody (dim d) := zero_le_one.trans (Price.Brody.bound _).one_le
  apply Finset.sum_nonneg
  intro i _
  have := drift_pos d i
  have := hz i
  positivity


lemma slippage_small {ε : ℝ} (pos : 0 < ε) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ z : ι → ℂ, (∀ i, H ≤ (z i).im) → slippage d z ≤ ε := by
  let n := fun i => (Price.brody (dim d) + d i) * drift d i
  let H := max 1 ((∑ i, n i) / ε)
  have hp : 0 < H := one_pos.trans_le (le_max_left ..)
  refine ⟨H, le_max_left .., fun z hz => le_trans ?_
    ((div_le_iff₀' hp).mpr ((div_le_iff₀ pos).mp (le_max_right ..)))⟩
  rw [Finset.sum_div]
  have b : 0 ≤ Price.brody (dim d) := zero_le_one.trans (Price.Brody.bound _).one_le
  refine Finset.sum_le_sum fun i _ =>
    div_le_div_of_nonneg_left (mul_nonneg (by positivity) (drift_pos d i).le) hp (hz i)

lemma motion_slide_le (hz : z ∈ upper) (s : ι → ℝ) (h : ∀ i, |s i| ≤ drift d i) :
    motion d z (slide z s) ≤ slippage d z := by
  have b : 0 ≤ Price.brody (dim d) := zero_le_one.trans (Price.Brody.bound _).one_le
  apply Finset.sum_le_sum
  intro i _
  rw [slide_im, min_self, slide, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right (by positivity)) (h i) (by positivity) (by positivity))
    (hz i).le


lemma left_slide_le (hz : z ∈ upper) {x y : ι → ℝ}
    (h : ∀ i, |x i - y i| ≤ drift d i) :
    left d z x ≤ left d z y + slippage d z := by
  rw [← sub_le_iff_le_add',left,left,← Finset.sum_sub_distrib]
  have b : 0 ≤ Price.brody (dim d) := zero_le_one.trans (Price.Brody.bound _).one_le
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, sub_sub_sub_cancel_left, mul_div_assoc]
  calc
    _ ≤ d i * |angle (z i) (x i) - angle (z i) (y i)| :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_sub_comm ..)) (by positivity)
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left b)
      ((angle_lip (hz i) _ _).trans (div_le_div_of_nonneg_right (h i) (hz i).le))
      (by positivity) (by positivity)

omit [Price.Brody] in
lemma left_mono (hz : z ∈ upper) : Monotone (left d z) :=
  fun _ _ xy => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (angle_antitone (hz i) (xy i)) _) (by positivity)

omit [Price.Brody] in
lemma right_anti (hz : z ∈ upper) : Antitone (right d z) :=
  fun _ _ xy => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (angle_antitone (hz i) (xy i)) (by positivity)


variable {d} {Γ : (ι → ℤ) → C ⥤ A} {r : TollRate}

omit [Price.Brody] [Fintype ι] in
lemma Near.temperate {x R} (h : Near z x R) (t : ∀ i, 1 ≤ (z i).im) :
    Temperate z x (max R 1) :=
  ⟨fun i => ⟨(h i).1.trans (le_max_left ..),(h i).2.trans (le_max_left ..)⟩,
    fun i => (inv_le_one_of_one_le₀ (t i)).trans (le_max_right ..)⟩

namespace Forecast

variable (g : Forecast d Γ P V r)
include g

omit [Price.Brody] in
lemma simple_ge (hz : z ∈ upper) {p X} (x) (e : (V z).Ge p X) :
    P.Ge (p - right d z (realInt x)) ((Γ x).obj X) :=
  Thread.ge_mono _ (g.eval_ge hz x e)
    (sub_le_sub_left (right_anti d hz (fun i => by simp [realInt])) _)

omit [Price.Brody] in
lemma simple_low (hz : z ∈ upper) {p X} (x) (e : (V z).Low p X) :
    P.Low (p + left d z (realInt x)) ((Γ x).obj X) :=
  P.low_mono (g.eval_low hz x e)
    (add_le_add le_rfl (left_mono d hz (fun i => by simp [realInt])))

/-- At height at least 1, mesh accuracy with explicit epsilon. -/
lemma accuracy {ε} (t : ∀ i, 1 ≤ (z i).im) (loss : slippage d z ≤ ε) :
    MeshAccuracy d Γ P (V z) z ε (fun R => r.cost (max R 1)) := by
  have hz : z ∈ upper := fun i => one_pos.trans_le (t i)
  have pos := (slippage_nonneg d hz).trans loss
  refine {
    complete := g.complete _
    eval_ge := fun x h => Thread.ge_mono _ (g.simple_ge hz x h) (sub_le_self _ pos)
    eval_low := fun x h => P.low_mono (g.simple_low hz x h) (le_add_of_nonneg_right pos)
    eval_mass := fun h => (g.meter hz).eval (h.temperate t)
    recover_mass := fun h => (g.meter hz).recover (h.temperate t)
    recover_ge := fun {p X} x h => ?_
    recover_low := fun {p X} x h => ?_
  }
  · let y := fun i => x i + d i
    have close : left d z (realInt y) ≤ left d z (realInt x) + slippage d z :=
      left_slide_le d hz (fun i => by simp [realInt,y,drift])
    refine Thread.ge_mono _ ((g.redeem hz).ge (p := p) y (fun j hj =>
      Thread.ge_mono _ (h _ ?_) (sub_le_self _ (toll_nonneg hj)))) (by linarith)
    intro i
    rw [Pi.sub_apply]; unfold y
    have := box_zero.mp hj i
    omega
  · refine (V z).low_mono ((g.redeem hz).low (p := p) x (fun j hj =>
      P.low_mono (h _ ?_) (le_add_of_nonneg_right (toll_nonneg hj))))
      (le_add_of_nonneg_right pos)
    intro i
    rw [Pi.add_apply]
    have := box_zero.mp hj i
    omega

end Forecast

theorem Thread.compare [Price.RelationAPI]
    {D E : DGCat.{0}} [Stable D] [Stable E] {B : TriCat.{0}}
    {Γ : (ι → ℤ) → D.triCat ⥤ A} {Δ : (ι → ℤ) → E.triCat ⥤ B}
    {Q : Price B} {F : Enh D E}
    {V : (ι → ℂ) → Price D.triCat} {W : (ι → ℂ) → Price E.triCat} {a b : ℝ}
    (h : Thread Γ Δ P Q F.h a b)
    (v : Survey d Γ P V (drift d))
    (g : Forecast d Δ Q W r) (hz : z ∈ upper) :
    Reached (V z) (W z) F.h (a + slippage d z) (b + slippage d z) := by
  refine h.reached_disp v g hz
    ((g.close hz (slide_upper hz _)).symm.disp.mono (motion_slide_le _ hz _ ?_))
    ((g.close hz (slide_upper hz _)).symm.disp.mono (motion_slide_le _ hz _ ?_))
  · intro i; rw [Pi.neg_apply,abs_neg,abs_of_pos (drift_pos d i)]
  · intro i; rw [abs_of_pos (drift_pos d i)]

end OAI.NumberTheory.Langlands.Probe
