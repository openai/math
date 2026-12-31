module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Passive

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Rail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Read
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Floating
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermExactAPI
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Honest trajectories

Markers can be compared across a positive-density array of echo primes.
Exactness of specialization at negative translations lets us compare
all lattice combinations and ranks. Translations on these trajectories are
isometric, and any fixed point is clear due to cheapness. Crucial in
designing clear tests that capture the relevant marker tensor pieces.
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

/-- Negative translations get cheap along the horizon, and match finite
cuts by specialization along echo germs. -/
structure Honest (A : d.R.Bundle) (x : ℝ → A.Cut) : Prop where
  cheap (s : ℝ) : A.Floats d.c.base (fun n => x (s + -n))
  echo {γ : ReturnGerm d.P} (e : d.c.Echo γ) (t : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), γ.distance A b (fun _ => x t)
      (fun n => x (t + -γ.time + -n)) ≤ b * ε

theorem goodGerm (γ : ReturnGerm d.P) : γ.Good := ⟨_, d.pv, .of_forall fun _ => mem_univ _⟩

namespace Honest

variable {d} {A : d.R.Bundle} {x y : ℝ → A.Cut}

theorem shift (hx : d.Honest A x) (s) : d.Honest A (fun t => x (s+t)) where
  cheap t := by simpa only [add_assoc] using hx.cheap (s+t)
  echo e t ε he := by simpa only [add_assoc] using hx.echo e (s+t) ε he

theorem floats (hx : d.Honest A x) {γ : ReturnGerm d.P} (e : d.c.Echo γ) (s : ℝ) :
    A.Floats γ.base (fun n => x (s + -n)) := e.base.symm ▸ hx.cheap s

theorem clear [GermRankAPI] {z : A.Cut} (hz : A.Clear z) :
    d.Honest A (fun _ => z) where
  cheap _ := hz.floats _
  echo _ _ _ he := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    rw [ReturnGerm.distance_eq,dist_self]
    exact mul_nonneg (le_of_lt hb) he.le

variable [GermExactAPI] [FloatingAPI]

private theorem echo_both (hx : d.Honest A x) (hy : d.Honest A y) (ha : A.Neutral)
    {γ : ReturnGerm d.P} (e : d.c.Echo γ) (t : ℝ) (ε : ℝ) (he : 0 < ε) :
    let s := t + -γ.time
    ∀ᶠ b in 𝓝[>] (0:ℝ),
      γ.distance A b (fun _ => x t ⊔ y t)
        (fun n => x (s + -n) ⊔ y (s + -n)) ≤ b * ε ∧
      γ.distance A b (fun _ => x t ⊓ y t)
        (fun n => x (s + -n) ⊓ y (s + -n)) ≤ b * ε := by
  intro s
  filter_upwards [hx.echo e t _ (half_pos he), hy.echo e t _ (half_pos he)] with b h k
  simp only [ReturnGerm.distance_eq] at h k ⊢
  have g := d.goodGerm γ
  have vx := A.visible_of_dense (x t)
  have vy := A.visible_of_dense (y t)
  rw [g.bar_sup b vx vy,g.bar_inf b vx vy,g.floats_sup b ha (hx.floats e s) (hy.floats e s),
    g.floats_inf b ha (hx.floats e s) (hy.floats e s)]
  have l := add_le_add h k
  rw [← mul_add, add_halves] at l
  have both := (rdist_sup_add_rdist_inf ..).trans l
  exact ⟨(le_add_of_nonneg_right (rdist_nonneg ..)).trans both,
    (le_add_of_nonneg_left (rdist_nonneg ..)).trans both⟩

theorem inf (hx : d.Honest A x) (hy : d.Honest A y) (ha : A.Neutral) :
    d.Honest A (fun t => x t ⊓ y t) where
  cheap t := (hx.cheap t).inf (hy.cheap t) ha
  echo e t ε he := (echo_both hx hy ha e t ε he).mono fun _ h => h.2

theorem sup (hx : d.Honest A x) (hy : d.Honest A y) (ha : A.Neutral) :
    d.Honest A (fun t => x t ⊔ y t) where
  cheap t := (hx.cheap t).sup (hy.cheap t) ha
  echo e t ε he := (echo_both hx hy ha e t ε he).mono fun _ h => h.1

private theorem compare (hx : d.Honest A x) (hy : d.Honest A y) (ha : A.Neutral) (t : ℝ) :
    dist (x t) (y t) = limUnder d.c.base (fun n => dist (x (0 + -n)) (y (0 + -n))) := by
  obtain ⟨γ,e,rfl⟩ := d.v.echo t
  rw [← e.base]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε he
  rw [zero_add]
  obtain ⟨b,h,k,hb⟩ := ((hx.echo e γ.time _ (half_pos he)).and
    ((hy.echo e γ.time _ (half_pos he)).and self_mem_nhdsWithin)).exists
  change 0 < b at hb
  rw [add_neg_cancel, ReturnGerm.distance_eq] at h k
  have g := d.goodGerm γ
  rw [← mul_le_mul_iff_right₀ (show 0 < max b 0 from lt_max_of_lt_left hb),
    ← abs_of_nonneg (le_max_right b 0), ← abs_mul, abs_of_nonneg (le_max_right b 0), mul_sub]
  rw [← g.dist_bar b (A.visible_of_dense _) (A.visible_of_dense _)]
  change |_ - max b 0 * γ.lim (fun i => dist (x (0 + -i.1)) (y (0 + -i.1)))| ≤ _
  rw [← g.dist_floats b ha (hx.floats e 0) (hy.floats e 0), max_eq_left hb.le]
  exact (dist_dist_dist_le ..).trans ((add_le_add h k).trans_eq (by rw [← mul_add, add_halves]))


theorem isometric (hx : d.Honest A x) (hy : d.Honest A y) (ha : A.Neutral) (t : ℝ) :
    dist (x t) (y t) = dist (x 0) (y 0) :=
  (compare hx hy ha t).trans (compare hx hy ha 0).symm

end Honest

theorem rail [GermExactAPI] [FloatingAPI] {A : d.R.Bundle} (ha : A.Neutral) :
    Rail {x | d.Honest A x} where
  bot := Honest.clear (show A.Clear ⊥ from A.d_bot)
  inf hx hy := Honest.inf hx hy ha
  sup hx hy := Honest.sup hx hy ha
  translate hx := Honest.shift hx
  iso hx hy := Honest.isometric hx hy ha

theorem capture [GermExactAPI] [FloatingAPI] {A : d.R.Bundle} (ha : A.Neutral)
    {f : A.Cut → ℝ} (hf : Delta.Gain f) {e : ℝ}
    (cap : ∀ a, f a ≤ e * rk a) (t : ℝ) :
    ∃ a, A.Clear a ∧ t * rk a ≤ f a ∧ ∀ x, d.Honest A x → ∀ ε,
      (∀ n : ℕ, e * rk (x 0) - ε ≤ f (x (-n))) →
      (e-t) * gap (x 0) a ≤ ε := by
  obtain ⟨a,ha₁,ha₂⟩ := (d.rail ha).capture hf cap t
  refine ⟨a, Bundle.Floats.clear (F := d.c.base) ?_ ha, ha₂⟩
  refine Bundle.Floats.closed fun ε he => ?_
  obtain ⟨x,hx,h⟩ := ha₁ ε he
  refine ⟨_, Honest.cheap hx 0, ?_⟩
  change ∀ᶠ n : ℤ in d.q.innerU, dist a (x (0 + -n)) ≤ ε
  filter_upwards [(eventually_ge_atTop 0).filter_mono d.probe.large] with n hn
  lift n to ℕ using hn
  rw [dist_comm,zero_add,Int.cast_natCast]
  exact (h n).le

/-- Marker trajectories are honest. -/
theorem mark_honest [EvalRank] [TangentAPI] {n} {B : Box d.L} (h : B.mass < (d.T n).width)
    {s} (hs : MeasurableSet s) :
    d.Honest (d.base n) (fun t => ((d.T n).mark (B.shift t)).cell s) where
  cheap t ε he := by
    obtain ⟨A,tr,rat,small⟩ := exists_trim (B.shift t) (d.T n).mult (half_pos he)
    have fit : A.mass < _ := tr.mass_lt.trans ((mass_shift ..).trans_lt h)
    apply (d.v.cheap n |>.left rat fit hs _ (half_pos he)).mono
    rintro z ⟨V,_,hd,hf⟩
    refine ⟨V, ?_, paid_iff.mp (hf.mono (half_le_self he.le))⟩
    have gap := (d.valid n).dist_mark_of_le (tr.shift (-z)).le
      (by simpa only [mass_shift]) s
    rw [mass_shift,mass_shift A,shift_shift] at gap
    rw [dist_comm]
    exact (dist_triangle _ _ _).trans ((add_le_add hd (gap.trans small.le)).trans_eq (add_halves ε))
  echo e t ε he := by
    simpa only [shift_shift, ← add_assoc] using d.v.match_echo d.pvU
      ((mass_shift B t).trans_lt h) hs e he

namespace Honest

variable {d} {A B : d.R.Bundle} {x : ℝ → A.Cut} {y : ℝ → B.Cut}

private theorem through (hx : d.Honest A x)
    (f : RankHom A.Cut B.Cut) {c : ℝ} (s : f.scale = c) (pos : 0 < c)
    (fee : ∀ {z ε}, Paid A z ε → Paid B (f z) (c * ε))
    (compat : ∀ (γ : ReturnGerm d.P) b u v,
      γ.distance B b (fun n => f (u n)) (fun n => f (v n)) = γ.distance A b u v * c) :
    d.Honest B (fun t => f (x t)) where
  cheap t ε he := by
    filter_upwards [hx.cheap t _ (div_pos he pos)] with n hn
    obtain ⟨z,hz,dz⟩ := hn
    refine ⟨f z, ?_, ?_⟩
    · change rdist (f _) (f _) ≤ _
      rw [RankHom.rdist_apply,s]
      exact (mul_le_mul_of_nonneg_left hz pos.le).trans_eq (mul_div_cancel₀ _ pos.ne')
    · simpa only [mul_div_cancel₀ _ pos.ne'] using paid_iff.mp (fee (paid_iff.mpr dz))
  echo {γ} e t ε he := by
    filter_upwards [hx.echo e t _ (div_pos he pos)] with b hb
    rw [compat γ b (fun _ => x t)]
    exact (mul_le_mul_of_nonneg_right hb pos.le).trans_eq
      (by rw [mul_assoc,div_mul_cancel₀ _ pos.ne'])

theorem left [GermSpecAPI] (hx : d.Honest A x) (hb : B.Neutral) (pb : 0 < B.rank) :
    d.Honest (A.tensor B) (fun t => up A B (x t)) := by
  apply through hx _ (up_scale ..) pb (fun h => h.up hb)
  intro γ b u v
  rw [γ.distance_eq,γ.distance_eq]
  have l := (d.goodGerm γ).left_bar A B b
  exact ((congrArg₂ dist (l u) (l v)).symm.trans ((γ.cyl_left A B).dist_map ..))

theorem right [GermSpecAPI] (hy : d.Honest B y) (ha : A.Neutral) (pa : 0 < A.rank) :
    d.Honest (A.tensor B) (fun t => back A B (y t)) := by
  apply through hy _ (back_scale ..) pa (fun h => h.back ha)
  intro γ b u v
  rw [γ.distance_eq,γ.distance_eq]
  have l := (d.goodGerm γ).right_bar A B b
  exact (congrArg₂ dist (l u) (l v)).symm.trans ((γ.cyl_right A B).dist_map ..)

end Honest
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
