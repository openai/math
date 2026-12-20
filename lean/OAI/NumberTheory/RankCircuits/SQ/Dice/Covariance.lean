/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.TupleMint

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
variable [Soundness]

abbrev Strategy := a.D → k.space.Sub

/-- Covariance penalty. -/
def penalty (P : a.Strategy) :=
  ∑ i, a.price i * a.avg (fun d => a.mean i fun o => (P d).leak (P (a.force i o d)))

omit [Soundness] in
@[legal] theorem legal_penalty : Legal a.penalty := by unfold penalty; legal

variable (g : a.Profile) (c : z.G.R)

/-- Adapted payoff, less the penalty. -/
def adapt (P : a.Strategy) :=
  a.avg (fun d => a.b.pay (a.masks g d) c (P d)) - a.penalty P

/-- Perturbed adapted payoff. -/
def hot (P : a.Strategy) :=
  a.avg (fun d => a.b.flash (a.masks g d) c (P d)) - a.penalty P

@[legal] theorem legal_hot : Legal a.hot := by unfold hot; legal

section
omit [Soundness]

theorem penalty_nonneg {P} (p : Legal P) : 0 ≤ a.penalty P := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (a.price_ok i).1.le
  focus_sum
  intro d
  focus_sum
  exact fun o => Sub.leak_nonneg ..

theorem penalty_sort {P Q} (p : Legal P) (q : Legal Q) :
    a.penalty (fun d => P d ⊓ Q d) + a.penalty (fun d => P d ⊔ Q d) ≤
      a.penalty P + a.penalty Q := by
  unfold penalty
  focus_sum
  intro i
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (a.price_ok i).1.le
  focus_sum
  intro d
  focus_sum
  intro o
  simpa only [Hom.id_stop,Hom.id_pass] using (Hom.id _).leak_stop_pass (P d)
    (P (a.force i o d)) (Q d) (Q (a.force i o d))

@[simp] theorem penalty_const (Z) : a.penalty (fun _ => Z) = 0 := by
  simp [penalty,mean]

end

theorem hot_adapt {P} (p : Legal P) : a.hot g c P =ₐ[k.T.v] a.adapt g c P := by
  unfold hot adapt
  vfocus_sum [a.avg]
  intro d
  xrtrop -triggers only [a.b.flash_pay (a.masks g d) c (P d)]

theorem hot_sort {P} (p : Legal P) (safe : ∀ d, k.Safe (P d)) (r : k.Drift) :
    (2 * a.hot g c P + a.avg (fun d => k.spark (r.act (P d)) (P d))).val ≤ₐ[k.J.v]
    (a.hot g c (fun d => r.act (P d) ⊓ P d) + a.hot g c (fun d => r.act (P d) ⊔ P d)).val := by
  have pen := a.penalty_sort (P := fun d => r.act (P d)) (by legal) p
  rw [show a.penalty (fun d => r.act (P d)) = a.penalty P by simp only [penalty,r.leak]] at pen
  unfold hot
  vfocus_sum
  intro d
  xrtrop -triggers (tier := 0) only [pen,
    Bank.flash_drift (a.support g d) (a.quiet g d) c (safe d) r]

variable {c}

theorem hot_safe (hc : k.T.Mod c) {P} (p : Legal P) (nn : 0 ≤ a.hot g c P) (d) :
    k.Safe (P d) := by
  obtain ⟨b,b₀,bm,point⟩ := a.draw.robust
  let f d := |k.sky.d (P d)|
  have ext : f d ≤ b * a.avg f := point f (by legal) (fun _ => abs_nonneg _) d
  have mod : k.T.Mod (a.avg f + a.avg (fun d => a.b.flash (a.masks g d) c (P d))).val := by
    vfocus_sum
    intro d'
    unfold f
    xrtrop -triggers only [a.b.flash_sky hc (a.masks g d') (P d'),k.sky_upper (P d')]
  unfold hot at nn
  change |k.sky.d (P d)| ≤ _ at ext
  xrtrop only [b₀,bm,mod,nn,a.penalty_nonneg p,ext]

attribute [local rich] penalty_same_sum

theorem hot_best (hc : k.T.Mod c) :
    ∃ P, Legal P ∧ (∀ d, k.Fixed (P d)) ∧ ∀ Q, Legal Q → a.hot g c Q ≤ a.hot g c P := by
  have stock := ((minted_sub (fun _ : fixed Unit => k.space)).tuples
    (fun _ => a.D) (by rich) (by rich)).stocked
  have nnprice i := (a.price_ok i).1.le
  obtain ⟨X,_,m⟩ := stock.max (fun _ x => a.hot g c x.val) (by
    unfold hot penalty avg mean Trial.avg
    rich)
  let P := (X (std ())).val
  have p : Legal P := (X (std ())).property
  have opt Q (h : Legal Q := by legal) : a.hot g c Q ≤ a.hot g c P := m (std ()) ⟨Q,h⟩
  refine ⟨P,p,fun d => spark_fixed (fun r => ?_),@opt⟩
  have nn : 0 ≤ a.hot g c P :=
    le_trans (by
      rw [hot,penalty_const,sub_zero]; focus_sum
      exact fun _ => (Bank.flash_bot ..).ge) (opt (fun _ => ⊥))
  let f d := k.spark (r.act (P d)) (P d)
  have e : a.avg f ≤ₐ[k.J.v] 0 := by
    unfold f
    xrtrop -triggers (tier := 0) only [a.hot_sort g c p (a.hot_safe g hc p nn) r,
      opt (fun d => r.act (P d) ⊓ P d), opt (fun d => r.act (P d) ⊔ P d)]
  obtain ⟨b,b₀,bm,h⟩ := a.draw.robust
  have ext : k.spark (r.act (P d)) (P d) ≤ b * a.avg f :=
    h f (by legal) (fun _ => k.spark_nonneg _ _) d
  xrtrop only [e,b₀,bm,ext]

variable (c)

/-- For fixed strategies, decouple the charges at cost the covariance penalty. -/
theorem decouple {P} (p : Legal P) (fixed : ∀ d, k.Fixed (P d)) :
    a.adapt g c P ≤ₐ[k.T.v] a.avg (fun d => a.value g c (P d)) := by
  rw [adapt,a.pay_collect g c P,penalty]
  vfocus_sum +swap [a.avg]
  intro d
  rw [formula]
  have cost : (∑ i, a.p i * a.tax g (P d) i).val ≤ₐ[k.T.v]
      ((∑ i, a.p i * a.mean i (fun o => a.fee (P (a.force i o d)) i (g.gate i o))) +
       (∑ i, a.price i * a.mean i (fun o => (P d).leak (P (a.force i o d))))).val := by
    vfocus_sum; intro i
    rw [tax]; vfocus_sum; intro o
    rw [price]
    xrtrop -triggers only [a.prob i,a.fee_le (fixed d) (fixed (a.force i o d)) i (g.gate i o)]
  xrtrop -triggers (tier := 0) only [cost]

variable {a g c}

/-- Covariance inequality. -/
theorem Win.cov {Z} (h : a.Win g c Z) (hc : k.T.Mod c) {P} (p : Legal P) :
    a.adapt g c P ≤ₐ[k.T.v] a.value g c Z := by
  obtain ⟨Q,q,f,opt⟩ := a.hot_best g hc
  have e : a.avg (fun d => a.value g c (Q d)) ≤ₐ[k.T.v] a.value g c Z := by
    vfocus_sum; exact fun d => h.bound _ (f d)
  xrtrop -triggers only [e,a.decouple g c q f,opt P p,a.hot_adapt g c p,a.hot_adapt g c q]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
