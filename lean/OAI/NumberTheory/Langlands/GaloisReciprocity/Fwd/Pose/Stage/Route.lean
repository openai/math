module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Frames

/-!
# Route to frames

Move along a line, with short-step transport composing around all short triangles.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

/-- A coherent path for local transport on a line. -/
theorem walk {X : ℝ → Type*} (R : ∀ t s, X t → X s → Prop) (x₀ : X 0)
    (refl : ∀ t x, R t t x x)
    (trans : ∀ {t s r x y z}, d.Short t s → d.Short t r → d.Short s r →
      R t s x y → R s r y z → R t r x z)
    (step : ∀ t s, d.Short t s → ∀ x, ∃ y, R t s x y)
    (uniq : ∀ {t s x y z}, R t s x y → R t s x z → y = z) :
    ∃ path : ∀ t, X t, ∀ t s, d.Short t s → R t s (path t) (path s) := by
  have symm {t s x y} (ts : d.Short t s) (h : R t s x y) : R s t y x := by
    obtain ⟨z,k⟩ := step s t ts.symm y
    rwa [uniq (refl t x) (trans ts (d.short _) ts.symm h k)]
  choose hop rel using step
  have pos := d.g.pos
  let tick (i : ℤ) := i*d.g.r
  have up (i) : d.Short (tick i) (tick (i+1)) := by
    simp [Short,tick,add_mul,abs_of_pos pos]
  have down (i) : d.Short (tick i) (tick (i-1)) := by
    simpa using (up (i-1)).symm
  let spine (i : ℤ) : X (tick i) :=
    i.inductionOn' 0 (by simpa [tick] using x₀)
      (fun j _ => hop _ _ (up j)) (fun j _ => hop _ _ (down j))
  have connect (i) : R _ _ (spine i) (spine (i+1)) := by
    rcases le_or_gt 0 i with h | h
    · unfold spine
      rw [Int.inductionOn'_add_one h]
      apply rel
    · have neg (n : ℤ) (hn : n ≤ 0) : R _ _ (spine (n-1)) (spine n) := by
        apply symm (down n)
        unfold spine
        rw [Int.inductionOn'_sub_one hn]
        apply rel
      have e := neg (i+1) (by omega)
      rwa [add_sub_cancel_right] at e
  let n (t) := ⌊t / d.g.r⌋
  have lo (t) : tick (n t) ≤ t := (le_div_iff₀ pos).mp (Int.floor_le _)
  have hi (t) : t < tick (n t) + d.g.r := by
    simpa [tick,n,add_mul] using (div_lt_iff₀ pos).mp (Int.lt_floor_add_one (t / d.g.r))
  have leg (t) : d.Short (tick (n t)) t :=
    abs_le.mpr (by constructor <;> linarith [lo t, hi t])
  let path (t) := hop _ _ (leg t) (spine (n t))
  have legR (t) : R _ _ (spine (n t)) (path t) := rel ..
  have claim (t s) (ts : d.Short t s) (le : t ≤ s) : R _ _ (path t) (path s) := by
    have bridge : d.Short t (tick (n s)) :=
      abs_le.mpr (by constructor <;> linarith [abs_le.mp ts, lo s, hi s])
    refine trans bridge ts (leg s) ?_ (legR s)
    have lower : n t ≤ n s := Int.floor_mono (by gcongr)
    have upper : n s ≤ n t + 1 := by
      unfold n
      rw [← Int.floor_add_one, ← div_self pos.ne', ← add_div]
      exact Int.floor_mono (by gcongr; linarith [abs_le.mp ts])
    rcases (show n s = n t ∨ n s = n t + 1 by omega) with e|e
    · rw [e]
      exact symm (leg _) (legR _)
    · rw [e] at bridge ⊢
      exact trans (leg t).symm bridge (up _) (symm (leg _) (legR _)) (connect _)
  refine ⟨path, fun t s ts => ?_⟩
  rcases le_total t s with le|le
  · exact claim _ _ ts le
  · exact symm ts.symm (claim _ _ ts.symm le)

abbrev Helm := Meter d.seed.Cut d.Gauge

private theorem chain (x y z : d.Helm) :
    (((z.push d.L₂) * (y.push d.L₁)⁻¹).push d.L₂₃).HasMul
      (((y.push d.L₂) * (x.push d.L₁)⁻¹).push d.L₁₂)
      (((z.push d.L₂) * (x.push d.L₁)⁻¹).push d.L₁₃) := by
  have j (a b : d.Helm) := (d.duo_commute a b).symm.joint.inv_right
  rw [(j y z).push_mul, (j x y).push_mul, (j x z).push_mul,
    Meter.push_inv, Meter.push_inv, Meter.push_inv]
  have zx : (z.push d.L₂).push d.L₁₃ = (z.push d.L₂).push d.L₂₃ := by
    refine Meter.ext fun _ _ => ?_
    rw [Meter.cell_push, Meter.cell_push, Meter.cell_push, Meter.cell_push,
      back_apply,Tip.cyl_last,back_apply,back_apply]
  have xx : (x.push d.L₁).push d.L₁₃ = (x.push d.L₁).push d.L₁₂ := by
    refine Meter.ext fun _ _ => ?_
    rw [Meter.cell_push, Meter.cell_push, Meter.cell_push, Meter.cell_push,
      up_apply, Tip.cyl_last, Tip.cyl_mid, up_apply, back_apply]
  have yx : (y.push d.L₂).push d.L₁₂ = (y.push d.L₁).push d.L₂₃ := by
    refine Meter.ext fun _ _ => ?_
    rw [Meter.cell_push, Meter.cell_push, Meter.cell_push, Meter.cell_push,
      back_apply, Tip.cyl_mid, back_apply]
  rw [yx,zx,xx]
  apply Meter.Commute.span ((d.duo_commute y z).symm.push _)
  · rw [← yx]
    exact (d.duo_commute x y).symm.push _
  · rw [← zx, ← xx]
    exact (d.duo_commute x z).symm.push _

namespace Chart
variable {d} (c : d.Chart)

/-- The two frames are related by the relative connector for those times. -/
def Thread (t s : ℝ) (x y : d.Helm) :=
  (c.move t s).HasMul (x.push d.L₁) (y.push d.L₂)

variable {c} {t s r : ℝ} {x y z : d.Helm}

theorem thread_iff :
    c.Thread t s x y ↔ c.move t s = y.push d.L₂ * (x.push d.L₁)⁻¹ := by
  constructor
  · exact fun h => h.inv_right.eq.symm
  · intro h
    unfold Thread
    rw [h]
    simpa using (d.duo_commute x y).symm.joint.inv_right.mul.inv_right

theorem Thread.trans (a : c.Thread t s x y) (b : c.Thread s r y z)
    (ts : d.Short t s) (tr : d.Short t r) (sr : d.Short s r) : c.Thread t r x z := by
  have h := c.triangle ts tr sr
  rw [thread_iff.mp a,thread_iff.mp b] at h
  exact thread_iff.mpr (Meter.push_injective (by rw [Tip.cyl_scale]; exact d.rank_pos _)
    (h.unique (d.chain x y z)))

theorem Thread.shift (h : c.Thread t s x y) (a : d.Gauge) :
    c.Thread t s (x.shift a) (y.shift a) := by
  rw [thread_iff,Meter.push_shift,Meter.push_shift,
    (d.duo_commute x y).symm.joint.shift_ratio]
  exact thread_iff.mp h

theorem Thread.unique (a : c.Thread t s x y) (b : c.Thread t s x z) : y = z :=
  Meter.push_injective (by rw [back_scale]; exact d.rank_pos _) (Meter.HasMul.unique a b)

/-- Existence of coherent frames. -/
theorem frames (good : d.Helm → Prop)
    (init : ∃ x, good x ∧ c.Thread 0 0 x x)
    (step : ∀ {t s x}, d.Short t s → good x → c.Thread t t x x →
      ∃ y, good y ∧ c.Thread s s y y ∧ c.Thread t s x y) :
    ∃ f : c.Frames, ∀ t, good (f.frame t) := by
  obtain ⟨x,hx⟩ := init
  let X t := {x // good x ∧ c.Thread t t x x}
  have path := d.walk (X := X) (fun t s a b => c.Thread t s a.1 b.1) ⟨x,hx⟩
    (fun _ a => a.2.2) (fun ts tr sr a b => a.trans b ts tr sr)
    (fun _ _ ts a =>
      let ⟨y,g,q,r⟩ := step ts a.2.1 a.2.2
      ⟨⟨y,g,q⟩, r⟩)
    (fun a b => Subtype.ext (a.unique b))
  obtain ⟨path,h⟩ := path
  exact ⟨⟨_,fun ts => h _ _ ts⟩,fun t => (path t).2.1⟩

end Chart

namespace Chart.Frames

variable {d} {c : d.Chart} (f : c.Frames)

theorem thread {t s} (h : d.Short t s) : c.Thread t s (f.frame t) (f.frame s) := f.relative h

/-- If we can translate frames coherently, and if a shift matches the translated
frame at one point, then the same shift works everywhere. -/
theorem at_all_times {r : ℝ} {v : ℝ → d.Helm}
    (hv : ∀ t s, d.Short t s → c.Thread (t+r) (s+r) (v t) (v s))
    {g} (h : v 0 = (f.frame (0+r)).shift g) :
    ∀ t, v t = (f.frame (t+r)).shift g := by
  refine d.short_induction h ?_
  intro t s ts ht
  apply (hv _ _ ts).unique
  rw [ht]
  exact (f.thread (ts.shift r)).shift g

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]

/-- The action on cuts determines a continuous action into the gauge group if each
motion carries frames to frames on the shifted line and these differ from the
original frames at time zero by some gauge. -/
theorem flight (act : Z → d.seed.Cut → d.seed.Cut) (time : Z → ℝ)
    (ontime : Continuous time) (time_mul : ∀ z w, time (z*w) = time z + time w)
    (one : ∀ t D, act 1 ((f.frame t).cell D) = (f.frame t).cell D)
    (mul : ∀ t D z w, act (z*w) ((f.frame t).cell D) = act w (act z ((f.frame t).cell D)))
    (cont : ∀ t D, Continuous (fun z => act z ((f.frame t).cell D)))
    (move : ∀ z, ∃ (v : ℝ → d.Helm) (g : d.Gauge),
      (∀ t D, act z ((f.frame t).cell D) = (v t).cell D) ∧
      (∀ t s, d.Short t s → c.Thread (t + time z) (s + time z) (v t) (v s)) ∧
      v 0 = (f.frame (0 + time z)).shift g) :
    ∃ γ : Z →* d.Gauge, Continuous γ ∧
      ∀ z D, act z ((f.frame 0).cell D) =
        ((f.frame (time z)).shift (γ z)⁻¹).cell D := by
  have := d.seed_nontrivial
  have ex (z) : ∃ g : d.Gauge, ∀ t D, act z ((f.frame t).cell D) =
      ((f.frame (t + time z)).shift g).cell D := by
    obtain ⟨v,g,q,r,e⟩ := move z
    exact ⟨g, fun t D => by rw [q, f.at_all_times r e t]⟩
  choose g shift using ex
  have unit : time 1 = 0 := by simpa using (time_mul 1 1).symm
  have one' : g 1 = 1 := by
    apply Meter.shift_injective (f.frame (0 + time 1))
    refine Meter.ext fun D _ => ?_
    rw [← shift,one,unit,zero_add,Meter.shift_one]
  have event (m : d.Helm) (a) {D} (h : MeasurableSet D) :
      (m.shift a).cell D = m.cell ((· * a) ⁻¹' D) := (m.read_self.shift a).cell_eq h
  have mul' (z w) : g (z*w) = g w * g z := by
    apply Meter.shift_injective (f.frame (0 + time (z*w)))
    refine Meter.ext fun D h => ?_
    rw [← shift, mul, shift z, event _ _ h, shift w, ← event _ _ h,
      Meter.shift_shift, time_mul, add_assoc]
  let γ : Z →* d.Gauge :=
    { toFun := fun z => (g z)⁻¹
      map_one' := by rw [one',inv_one]
      map_mul' := fun z w => by rw [mul',mul_inv_rev] }
  have cell (z D) : act z ((f.frame 0).cell D) =
      ((f.frame (time z)).shift (γ z)⁻¹).cell D := by
    change _ = ((f.frame _).shift (g z)⁻¹⁻¹).cell D
    rw [shift,zero_add,inv_inv]
  refine ⟨γ, continuous_of_continuousAt_one γ ?_, cell⟩
  unfold ContinuousAt
  rw [map_one]
  have tending := ontime.tendsto 1
  rw [unit] at tending
  refine f.shifts_small tending fun D => ?_
  have h := (cont 0 D).tendsto 1
  rw [one] at h
  exact h.congr (fun z => cell z D)

end Chart.Frames

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
