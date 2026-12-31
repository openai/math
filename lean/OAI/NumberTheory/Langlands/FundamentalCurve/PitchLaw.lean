module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Stage

/-!
# Pitch agreement from score laws
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup Filter Topology

namespace Scores

variable {G : Ground} {A : Arena G} {M : Type} [AddCommGroup M]
  (s : Scores A M) [s.Laws] {p : A.Pt} {x y : M}

def mist (p : A.Pt) (x) := x - s.tan p x

theorem mist_strict (h : s.StrictAt p x) : s.StrictAt p (s.mist p x) :=
  h.sub ((s.clear_tan h).strictAt _)

theorem mist_zero (h : s.StrictAt p x) : s.q p 0 (s.mist p x) = 0 := by
  rw [← s.rank_tan (s.mist_strict h), mist, s.tan_sub h ((s.clear_tan h).strictAt _),
    s.tan_clear p (s.clear_tan h), sub_self]
  exact s.rank_eq_zero.mpr rfl

theorem mist_close (h : s.StrictAt p x) (g : s.StrictAt p y) (d) :
    s.q p d (s.mist p x) ≤ s.q p d (s.mist p y) + 2 * s.rank (x-y) := by
  have k := h.sub g
  have e : s.mist p x = s.mist p y + s.mist p (x-y) := by
    unfold mist; rw [s.tan_sub h g]; abel
  rw [e]
  refine (s.q_add _ (s.mist_strict g) (s.mist_strict k)).trans (by
    gcongr
    refine (s.q_le _ (s.mist_strict k)).trans ?_
    rw [two_mul,mist,sub_eq_add_neg _ (s.tan ..)]
    refine (s.rank_add _ _).trans ?_
    rw [s.rank_neg]; gcongr; exact s.rank_tan_le k)

theorem mist_tr {z : G.Z} (h : s.StrictAt (z • p) x) (d) :
    s.q p (scale z * d) (s.mist p (s.tr z x)) =
      s.q (z • p) d (s.mist (z • p) x) := by
  rw [← s.q_tr _ _ _ (s.mist_strict h)]
  unfold mist
  rw [s.tan_tr _ _ h, s.tr_sub _ h.rat (s.clear_tan h).rat,
    s.tr_clear _ (s.clear_tan h)]

theorem mist_gap (h : s.StrictAt p x) (g : s.StrictAt p y)
    (e : s.tan p x = s.tan p y) (d) :
    s.q p d (x-y) ≤ s.q p d (s.mist p x) + s.q p d (s.mist p y) := by
  have i := s.q_add d (s.mist_strict h) (s.mist_strict g).neg
  rw [s.q_neg _ (s.mist_strict g)] at i
  rwa [show x-y = s.mist p x + -s.mist p y by unfold mist; rw [e]; abel]

theorem nearly (h : s.rat x) (z : G.Z) :
    Tendsto (fun w => s.rank (s.tr w x - s.tr z x)) (𝓝 z) (𝓝 0) := by
  have t : Tendsto (fun w => z⁻¹ * w) (𝓝 z) (𝓝 1) := by
    rw [← inv_mul_cancel z]; exact (continuous_const.mul continuous_id).tendsto z
  simpa only [Function.comp_def, ← s.tr_mul _ _ h, mul_inv_cancel_left] using
    (s.tendsto_tr (s.rat_tr z h)).comp t

theorem mist_uniform (h : ∀ z : G.Z, s.StrictAt (z • p) x)
    (c : ∀ y, s.StrictAt p y → ContinuousAt (fun d => s.q p d y) 0)
    {R : Set G.Z} (cp : IsCompact R) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ R, ∀ a, a ≤ d →
      s.q (z • p) a (s.mist (z • p) x) ≤ r := by
  refine cp.induction_on ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro _ _ i ⟨d,hd,u⟩
    exact ⟨d,hd,fun _ e => u _ (i e)⟩
  · rintro _ _ ⟨d,hd,u⟩ ⟨d',hd',u'⟩
    refine ⟨_, lt_min hd hd',fun z e a i => e.elim
      (fun h => u _ h _ (le_min_iff.mp i).1)
      (fun h => u' _ h _ (le_min_iff.mp i).2)⟩
  intro z _
  have i := c _ (s.mist_strict (h z).tr)
  unfold ContinuousAt at i
  dsimp only at i
  rw [s.mist_zero (h z).tr] at i
  obtain ⟨d,hd,di⟩ := ((eventually_mem_nhdsWithin (a := 0) (s := Set.Ioi (0 : ℝ))).and
    ((i.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (half_pos hr)))).exists
  change 0 < d at hd
  have di : s.q p d (s.mist p (s.tr z x)) < r/2 := di
  let m := scale z + 1
  have mz : scale z < m := lt_add_one _
  have pm := (scale_pos z).trans mz
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (((continuous_scale.tendsto z).eventually
    (gt_mem_nhds mz)).and ((s.nearly (h z).rat z).eventually
      (gt_mem_nhds (show 0 < r/4 by positivity)))), d/m, div_pos hd pm, ?_⟩
  rintro w ⟨mw,err⟩ a ha
  change s.rank _ < r/4 at err
  have ad : scale w * a ≤ d := by
    calc
      _ ≤ scale w * (d/m) := by gcongr; exact (scale_pos w).le
      _ ≤ m * (d/m) := by gcongr
      _ = d := mul_div_cancel₀ _ pm.ne'
  rw [← s.mist_tr (h w)]
  refine (s.q_mono (s.mist_strict (h w).tr) ad).trans
    ((s.mist_close (h w).tr (h z).tr d).trans ?_)
  linarith only [err,di]

end Scores
namespace Standard.StageData
open Shadow

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P} {E : Nat.Primes → Type}
  (D : StageData E A d)

/-- Pitch circle and aperture law hypotheses. -/
structure Tone : Prop where
  over {p} (e : E p) : D.circles.over p (D.center e)
  orbit (p) : ∃ a, D.circles.over p a ∧
    (∀ y, D.sc.StrictAt a y → ContinuousAt (fun t => D.sc.q a t y) 0) ∧
    ∃ R : Set G.Z, IsCompact R ∧
      ∀ b, D.circles.over p b → ∃ z ∈ R, z • a = b
  period {p} (e : E p) (x y : ℝ) : (x : Pitch p) = y →
    time G x • D.center e = time G y • D.center e
  rank (x) : D.scope.rank x = D.sc.rank x
  pole {p} (e : E p) {x} {a : ℝ} : D.sc.rat x → 0 ≤ a → -↑a ≤ D.sc.depth (D.center e) x →
    (D.scope.window e).pole a x
  q {p} (e : E p) {x t} : D.sc.StrictAt (D.center e) x → 0 ≤ t →
    (D.scope.window e).q 0 t x = D.sc.q (D.center e) t x

variable {D}

theorem Tone.good (g : D.Tone) : D.Good where
  over := g.over
  rank := g.rank
  pole := g.pole
  q := g.q
  pitched := by
    intro S x p h hp
    have over (a) (ha : D.circles.over p a) : D.sc.StrictAt a x :=
      ⟨h.rat,h.retained hp ha⟩
    have k (e : E p) t := over _ (D.circles.action (g.over e) (time G t))
    constructor
    · intro t e
      exact g.pole e (k e t).tr.rat le_rfl (by simpa [profile] using (k e t).tr.ok)
    intro r hr
    obtain ⟨a,ha,ct,R,cp,on⟩ := g.orbit p
    obtain ⟨w,hw,m⟩ := D.sc.mist_uniform
      (fun z => over _ (D.circles.action ha z)) ct cp (half_pos hr)
    refine ⟨w,hw,fun t u e i l pl tl ul => ?_⟩
    unfold profile
    rw [g.q e ((k e t).tr.sub (k e u).tr) pl]
    refine (D.sc.mist_gap (k e t).tr (k e u).tr ?_ l).trans ?_
    · rw [D.sc.tan_tr _ _ (k e t), D.sc.tan_tr _ _ (k e u), g.period e _ _ i]
    · have n t (tl : l ≤ w * Real.exp t) :
          D.sc.q (D.center e) l (D.sc.mist (D.center e) (D.sc.tr (time G t) x)) ≤ r/2 := by
        rw [mul_comm] at tl
        change _ ≤ scale (time G t) * w at tl
        refine (D.sc.q_mono (D.sc.mist_strict (k e t).tr) tl).trans ?_
        rw [D.sc.mist_tr (k e t)]
        obtain ⟨z,hz,ez⟩ := on _ (D.circles.action (g.over e) (time G t))
        rw [← ez]
        exact m z hz w le_rfl
      exact (add_le_add (n _ tl) (n _ ul)).trans (add_halves r).le

end Standard.StageData
end OAI.NumberTheory.Langlands.FundamentalCurve
