module

public import OAI.NumberTheory.Langlands.Price.HoloOn.HoloDef
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import OAI.NumberTheory.Langlands.Price.Schwarz
import OAI.NumberTheory.Langlands.Price.CompareBasic

/-!
# Log-subharmonicity

P4 `windows:schwarz`. Use the expense maximum principle after local
holomorphic twisting by the given harmonic test.
-/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Metric Filter Topology InnerProductSpace

/-- A continuous nonnegative function with subharmonic log.
Comparison definition, writing `log f ≤ g` as `f ≤ exp g` so that
log zero is minus infinity. -/
public structure LogSubharmonic (f : ℂ → ℝ) (s : Set ℂ) : Prop where
  nonneg : ∀ z ∈ s, 0 ≤ f z
  continuousOn : ContinuousOn f s
  compare (u : Set ℂ) : IsCompact u → u ⊆ s →
    ∀ g : ℂ → ℝ, ContinuousOn g u → HarmonicOnNhd g (interior u) →
      (∀ z ∈ frontier u, f z ≤ Real.exp (g z)) → ∀ z ∈ u, f z ≤ Real.exp (g z)

variable {C : TriCat.{0}} {p : ℂ → Price C} {s : Set ℂ}
    {t : ℂ → C → ℝ} (h : Gauge p t s)

include h in
private lemma twist {g : ℂ → ℝ} (cg : ContinuousOn g s)
    (hg : HarmonicOnNhd g (interior s)) :
    Gauge p (fun z X => Real.exp (-g z) * t z X) s where
  holo := h.holo
  expense z hz := by
    have e := h.expense z hz
    exact ⟨fun X => mul_nonneg (Real.exp_pos _).le (e.nonneg X),
      Real.exp (-g z) * (p z).best (t z), fun X => by rw [mul_assoc]; gcongr; exact e.le X⟩
  subadd z hz := by
    intro _ _ _ _ c
    dsimp
    rw [← mul_add]
    gcongr
    exact h.subadd z hz c
  varies z hz ε e := by
    let a := fun w => Real.exp (-g w)
    let b := (p z).best (t z)
    let δ := ε / 2 / a z
    have pos w : 0 < a w := Real.exp_pos _
    have ca : ContinuousWithinAt a s z := (cg z hz).neg.rexp
    have d : 0 < δ := div_pos (by positivity) (pos z)
    have v : ∀ᶠ w in 𝓝[s] z, a w * δ + |a w - a z| * b < ε := by
      apply ((ca.mul_const δ).add ((ca.sub_const (a z)).abs.mul_const b)).tendsto.eventually_lt_const
      simp [δ,mul_div_cancel₀ _ (pos z).ne',e]
    filter_upwards [v,h.varies z hz δ d] with w hw l X
    change |a w * _ - a z * _| ≤ _
    rw [← sub_add_sub_cancel (a w * _) (a w * t z X), ← mul_sub, ← sub_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (pos w),abs_of_nonneg ((h.expense z hz).nonneg X)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.le ((p z).mass_nonneg X))
    rw [add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (l X) (pos w).le)
      (mul_le_mul_of_nonneg_left ((h.expense z hz).le X) (abs_nonneg _))
  supports z hz := by
    obtain ⟨u,uz,sp⟩ := h.supports z hz
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem uz (isOpen_interior.mem_nhds hz))
    obtain ⟨F,d,e⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
      (show HarmonicOnNhd g (ball z r) from fun _ hw => hg _ (sub hw).2)
    change ∀ ⦃w⦄, w ∈ ball z r → (F w).re = g w at e
    refine ⟨_, ball_mem_nhds z rp, fun X => ?_⟩
    obtain ⟨f,df,n,b⟩ := sp X
    refine ⟨fun w => Complex.exp (-F w) * f w,
      d.differentiableOn.neg.cexp.mul (df.mono fun _ hw => (sub hw).1), ?_, fun w hw => ?_⟩
    · rw [norm_mul,Complex.norm_exp,Complex.neg_re,e (mem_ball_self rp),n]
    · rw [norm_mul,Complex.norm_exp,Complex.neg_re,e hw]
      gcongr; exact b _ (sub hw).1

include h in
private lemma best_log : LogSubharmonic (fun z => (p z).best (t z)) s where
  nonneg z hz := (h.expense z hz).best_nonneg
  continuousOn := h.continuousOn
  compare u hu sub g cg hg bd z hz := by
    refine (h.expense z (sub hz)).best_le (Real.exp_pos _).le (fun X => ?_)
    have th := twist (h.mono sub) cg hg
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg,
      ← one_mul ((p z).mass X)]
    refine th.max_principle hu zero_le_one ?_ hz X
    intro w hw Y
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), one_mul]
    exact (h.expense w (sub (hu.isClosed.frontier_subset hw))).at_best (bd w hw) Y

include h in
private lemma personal_log (X : C) (c : ContinuousOn (fun z => t z X) s) :
    LogSubharmonic (fun z => t z X) s where
  nonneg z hz := (h.expense z hz).nonneg X
  continuousOn := c
  compare u hu sub g cg hg bd z hz := by
    have th := twist (h.mono sub) cg hg
    have r w a : Real.exp (-g w) * a ≤ 1 ↔ a ≤ Real.exp (g w) := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    refine (r _ _).mp (NoCap.max_const ?_ hu (cg.neg.rexp.mul (c.mono sub))
      (fun w hw => (r _ _).mpr (bd w hw)) hz)
    intro w hw
    obtain ⟨v,vw,sp⟩ := th.supports w hw
    obtain ⟨f,d,e,b⟩ := sp X
    refine NoCap.of_disk _ vw ?_
    intro δ δp sv a da ba
    exact e.ge.trans (disk_norm δp da (d.mono sv) (fun x hx =>
      (b x (sv (sphere_subset_closedBall hx))).trans (ba x hx)))

private lemma single {D : TriCat.{0}} {q : ℂ → Price D} {F : C ⥤ D}
    (hp : HoloOn p s) (hq : HoloOn q s) (e : TriCat.Exact F)
    (b : ∀ z ∈ s, ∃ K, ∀ X, (q z).mass (F.obj X) ≤ K * (p z).mass X) :
    Gauge p (fun z X => (q z).mass (F.obj X)) s := by
  simpa using mass_gauge hp (fun _ : Unit => q) (fun _ => F) (fun _ => hq) (fun _ => e)
    (by simpa using b)

/-- P4 windows:schwarz. The operator norm is the least nonnegative
mass-bound factor (thus zero also when all objects are zero).
Pointwise boundedness suffices; no completeness needed. -/
public theorem schwarz_theorem (hp : HoloOn p s) :
    (∀ X, LogSubharmonic (fun z => (p z).mass X) s) ∧
    ∀ {D : TriCat.{0}} {q : ℂ → Price D} (F : C ⥤ D),
      HoloOn q s → TriCat.Exact F →
      (∀ z ∈ s, ∃ K, ∀ X, (q z).mass (F.obj X) ≤ K * (p z).mass X) →
      ∃ M, LogSubharmonic M s ∧ ∀ z ∈ s,
        IsLeast {a | 0 ≤ a ∧ ∀ X, (q z).mass (F.obj X) ≤ a * (p z).mass X} (M z) := by
  constructor
  · exact fun X => personal_log
      (single hp hp (TriCat.exact_id C) (fun _ _ => ⟨1, fun _ => le_of_eq (one_mul _).symm⟩))
      X ((continuous_mass X).comp_continuousOn hp.continuousOn)
  · intro D q F hq e b
    have g := single hp hq e b
    exact ⟨_, best_log g, fun z hz => (g.expense z hz).isLeast⟩

end OAI.NumberTheory.Langlands.Price
