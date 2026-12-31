module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Sweep.Major

/-!
# Monetizing the integrated rate

Split off full-rank baselines at the low end. The vertical books pay for
remaining option terms. The horizontal integrals are sweep first and
second moments. In charged mode the penalty supplies the pin benefit,
up to window and separation errors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

def soft (g T t : ℝ) := max (t-(g+T)) 0 + min (t-(g-T)) 0

@[fun_prop] lemma soft_cont (g T) : Continuous (soft g T) := by unfold soft; fun_prop

lemma soft_upper {g T t} (h : 0 ≤ T) (ht : g+T ≤ t) :
    soft g T t = t-(g+T) := by
  rw [soft,max_eq_left (by linarith), min_eq_right (by linarith),add_zero]

lemma soft_core {g T t} (ht : t ∈ Icc (g-T) (g+T)) : soft g T t = 0 := by
  rw [soft,max_eq_right (sub_nonpos.mpr ht.2), min_eq_right (sub_nonneg.mpr ht.1),add_zero]

lemma soft_lower {g T t} (h : 0 ≤ T) (ht : t ≤ g-T) :
    soft g T t = t-(g-T) := by
  rw [soft,max_eq_right (by linarith), min_eq_left (by linarith),zero_add]

lemma intg_center_right {f : ℝ → ℝ} (hf : Continuous f) (g R) :
    intg g (g+R) f = intg 0 R (fun t => f (g+t)) := by
  rw [intg_translate _ _ hf, add_zero]

lemma intg_center_left {f : ℝ → ℝ} (hf : Continuous f) (g R) :
    intg (g-R) g f = intg 0 R (fun t => f (g-t)) := by
  have e := intg_reflect 0 R (f := fun t => f (g+t)) (by fun_prop)
  rw [intg_translate _ _ hf, neg_zero, add_zero] at e
  exact e.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {G : Game E n}

lemma Plan.vertical (p : Plan E n) (G : Game E n) (i : Fin n) (l h : ℝ) :
    intg (p.g i) h (fun t => (G.V i).c (p.hit i t)) +
      intg l (p.g i) (fun t => (G.V i).p (p.hit i t)) ≤
      p.T * (G.V i).tail (p.a i) 0 + G.budget i (p.a i) / p.lam := by
  have hc := (G.V i).cc.comp (p.hit_cont i)
  have hp := (G.V i).pc.comp (p.hit_cont i)
  change Continuous (fun t => (G.V i).c (p.hit i t)) at hc
  change Continuous (fun t => (G.V i).p (p.hit i t)) at hp
  let g := p.g i
  obtain ⟨R,hR,hh,hl⟩ := ((eventually_ge_atTop p.T).and
    ((eventually_ge_atTop (h-g)).and (eventually_ge_atTop (g-l)))).exists
  apply le_trans (b := intg g (g+R) (fun t => (G.V i).c (p.hit i t)) +
    intg (g-R) g (fun t => (G.V i).p (p.hit i t)))
  · rw [← intg_chain g h (g+R), ← intg_chain (g-R) l g]
    exact add_le_add (le_add_of_nonneg_right (intg_nonneg (by linarith) hc
      fun _ _ => Book.cpos ..)) (le_add_of_nonneg_left (intg_nonneg (by linarith) hp
      fun _ _ => Book.ppos ..))
  let f t := (G.V i).c (p.hit i (g+t)) + (G.V i).p (p.hit i (g-t))
  let b := (G.V i).tail (p.a i)
  have cf : Continuous f :=
    (hc.comp (continuous_const.add continuous_id)).add (hp.comp (continuous_const.sub continuous_id))
  have cb : Continuous b := Book.tail_cont ..
  have strike t : p.hit i t = p.a i + p.lam * soft g p.T t := rfl
  rw [intg_center_right hc, intg_center_left hp, ← Abacus.add]
  change intg 0 R f ≤ _
  rw [← intg_chain 0 p.T R]
  apply add_le_add
  · have e : intg 0 p.T f = intg 0 p.T (fun _ => b 0) := by
      refine intg_congr p.hT cf continuous_const fun t ht => ?_
      unfold f b
      rw [strike,strike,soft_core,soft_core,mul_zero,add_zero,Book.tail0]
      all_goals constructor <;> linarith [ht.1,ht.2]
    rw [e,intg_const,sub_zero]
  · have e : intg p.T R f = intg 0 (R-p.T) (fun t => b (p.lam*t)) := by
      rw [show intg p.T R f = intg 0 (R-p.T) (fun t => f (p.T+t)) by
        rw [intg_translate _ _ cf,add_zero,add_sub_cancel]]
      refine intg_congr (sub_nonneg.mpr hR) (by fun_prop) (by fun_prop) fun t ht => ?_
      unfold f b
      rw [strike,strike,Book.tail,soft_upper p.hT (by linarith [ht.1]),
        soft_lower p.hT (by linarith [ht.1])]
      ring_nf
    rw [e,intg_dilate _ _ cb p.hlam.ne', mul_zero,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (G.enough i _ (mul_nonneg p.hlam.le
      (sub_nonneg.mpr hR))) (inv_pos.mpr p.hlam).le

namespace Sweep

variable (S : Sweep G) (p : Plan E n)

/-- Integrate against demand, less full demand below g. -/
def paid (i : Fin n) (x : E) (l h g : ℝ) : Abacus ℝ where
  read f := intg g h (fun t => f t * S.r i x t) -
    intg l g (fun t => f t * (G.m i - S.r i x t))
  add f f' := by simp only [add_mul,Abacus.add]; ring
  mul c f := by simp only [mul_assoc,Abacus.mul,← mul_sub]

lemma paid_eq (i x l h g) (f : ℝ → ℝ) :
    intg l h (fun t => f t * S.r i x t) =
      S.paid i x l h g f + intg l g f * G.m i := by
  rw [← intg_chain l g h,← Abacus.mul']
  simp only [paid,mul_sub,Abacus.sub]
  ring

section

variable (i : Fin n) (x : E) {l h : ℝ}
    (hl : l ≤ -(S.rad x)) (hh : S.rad x ≤ h)
include hl hh

lemma paid_const (g c) : S.paid i x l h g (fun _ => c) = c * S.bal i x g := by
  simp only [paid,Abacus.mul, ← mul_sub, ← subC, ← subP, S.high i x hh,
    S.low i x hl, sub_zero, bal]

lemma paid_sub (g) : S.paid i x l h g (fun t => t-g) = S.cost i x g 0 := by
  simp only [paid,S.right_moment i x _ _ hh,S.left_moment i x _ _ hl,sub_neg_eq_add,cost_zero]

lemma paid_soft (g T) (hT : 0 ≤ T) (lo : l ≤ g-T) (hi : g+T ≤ h) :
    S.paid i x l h g (soft g T) = S.cost i x g T := by
  have core (a b) (ha : g-T ≤ a) (hb : b ≤ g+T) (hab : a ≤ b)
      (f : ℝ → ℝ) (hf : Continuous f) :
      intg a b (fun t => soft g T t * f t) = 0 := by
    rw [← (intg a b).zero]
    refine intg_congr hab (by fun_prop) continuous_const (fun t ht => ?_)
    rw [soft_core ⟨ha.trans ht.1,ht.2.trans hb⟩,zero_mul]
  simp only [paid]
  rw [← intg_chain g (g+T) h, ← intg_chain l (g-T) g,
    core g (g+T) (by linarith) le_rfl (by linarith) _ (by fun_prop),
    core (g-T) g le_rfl (by linarith) (by linarith) _ (by fun_prop),
    add_zero,zero_add,cost,← sub_neg_eq_add (S.right ..),
    ← S.left_moment i x (g-T) l hl, ← S.right_moment i x (g+T) h hh]
  exact congrArg₂ (· - ·)
    (intg_congr hi (by fun_prop) (by fun_prop) fun t ht => by rw [soft_upper hT ht.1])
    (intg_congr lo (by fun_prop) (by fun_prop) fun t ht => by rw [soft_lower hT ht.2])

end

/-- Guaranteed pin gain, per unit charge multiplier M. -/
def gain (i : Fin n) (x : E) (g : ℝ) :=
  G.pin i x g S.ℓ - S.cavg i x (g+S.s) - S.P i x (g-S.s) - G.tail x S.k

lemma gain_cont (i g) : Continuous (fun x => S.gain i x g) := by
  have hp : Continuous (fun x => G.pin i x g S.ℓ) :=
    (G.pin_cont i S.pos).comp (continuous_id.prodMk continuous_const)
  unfold gain cavg
  fun_prop

private lemma tax_pos (i x t) : 0 ≤ S.tax i x t := by
  rw [tax,G.penalty]
  exact div_nonneg (mul_nonneg G.hM ((le_max_left ..).trans (le_max_left ..))) S.pos.le

private lemma tax_tail (i x t) :
    G.M * (G.c i - (G.m i - S.r i x t)) ≤ S.tax i x t := by
  rw [tax,G.penalty,le_div_iff₀ S.pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ ((le_max_right ..).trans (le_max_left ..))) G.hM
  rw [sub_mul,sub_mul,r,div_mul_cancel₀ _ S.pos.ne']
  linarith

private lemma tax_core (i x) {g u : ℝ} (hg : |g| ≤ S.k) (hu : u ∈ Icc (-S.s) S.s) :
    G.M * (G.pin i x (g+u) S.ℓ + S.s * G.c i - (G.H i x).c (g+S.s+u) - G.tail x S.k)
      ≤ S.ℓ * S.tax i x (g+u) := by
  let P := S.cut (g+u-S.offset i) i.castSucc
  have eg := abs_le.mp hg
  have iso := G.isolate i x P S.k
    (fun j hj => by
      unfold P cut tag; rw [ite_eq_left (show j.castSucc < i.castSucc from hj)]
      linarith only [S.gap hj,eg.2,hu.2])
    (fun j hj => by
      unfold P cut tag
      rw [ite_eq_right (show ¬ j.castSucc < i.castSucc from hj.not_gt)]
      linarith only [S.gap hj,eg.1,hu.1])
  have hP : P i = g+S.s+u := by unfold P; rw [cut_before,tag]; ring
  rw [hP] at iso
  rw [tax,mul_div_cancel₀ _ S.pos.ne', G.penalty]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right ..)) G.hM
  have mid : (P i + S.cut (g+u-S.offset i) i.succ i)/2 = g+u := by
    rw [hP,cut_after,tag]; ring
  rw [mid, show S.ℓ/2 = S.s by unfold ℓ; ring]
  unfold P at iso
  linarith only [iso]

private lemma core_int (i x) {g} (hg : |g| ≤ S.k) :
    G.M * (G.pin i x g S.ℓ + S.s * G.c i - S.cavg i x (g+S.s) - G.tail x S.k) ≤
      intg (g-S.s) (g+S.s) (S.tax i x) := by
  have cp : Continuous (fun u => G.pin i x (g+u) S.ℓ) :=
    (G.pin_cont i S.pos).comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have pin : G.pin i x g S.ℓ ≤ win S.s (fun u => G.pin i x (g+u) S.ℓ) := by
    have h := win_mono S.hs continuous_const (cp.add (cp.comp continuous_neg))
      (fun u _ => G.pin_mid i x g u S.pos)
    change win S.s (fun _ => _) ≤ win S.s (fun u => G.pin i x (g+u) S.ℓ +
      G.pin i x (g+ -u) S.ℓ) at h
    rw [win_const S.hs, Abacus.add, win_eq, win_eq, intg_reflect _ _ cp, neg_neg] at h
    rw [win_eq]; linarith only [h]
  have h := win_mono S.hs (f := fun u =>
    G.M * (G.pin i x (g+u) S.ℓ + S.s * G.c i - (G.H i x).c (g+S.s+u) - G.tail x S.k))
    (g := fun u => S.ℓ * S.tax i x (g+u)) (by fun_prop) (by fun_prop)
    (fun u hu => S.tax_core i x hg hu)
  rw [Abacus.mul,Abacus.sub,Abacus.sub,Abacus.add,win_const S.hs,win_const S.hs,
    Abacus.mul] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub (add_le_add pin le_rfl) le_rfl) le_rfl) G.hM
  · rw [win_eq,show 2*S.s = S.ℓ from rfl,mul_inv_cancel_left₀ S.pos.ne',
      intg_translate _ _ (by fun_prop)]
    rfl

lemma tax_estimate (i x g) (hg : |g| ≤ S.k) {l h} (hl : l ≤ -(S.rad x))
    (lo : l ≤ g-S.s) (hi : g+S.s ≤ h) :
    G.M*(S.gain i x g + (g-l)*G.c i) ≤ intg l h (S.tax i x) := by
  have h₁ := intg_mono lo (f := fun t => G.M * (G.c i - (G.m i-S.r i x t)))
    (g := S.tax i x) (by fun_prop) (by fun_prop) (fun t _ => S.tax_tail ..)
  rw [Abacus.mul,Abacus.sub,intg_const,← subP,S.low i x hl] at h₁
  have h₃ := intg_nonneg hi (f := S.tax i x) (by fun_prop) (fun _ _ => S.tax_pos ..)
  rw [← intg_chain l (g-S.s) h, ← intg_chain (g-S.s) (g+S.s) h, gain]
  linarith only [h₁,S.core_int i x hg,h₃]

/-- Predicted income using moments. -/
def quoteAt (i : Fin n) (x : E) :=
  (p.a i + G.D.cross (p.u i) p.w)*S.bal i x (p.g i) +
  2*G.D p.w*S.cost i x (p.g i) 0 +
  p.lam*S.cost i x (p.g i) p.T +
  G.D (p.u i)*G.m i +
  p.g i * G.y i +
  (p.T * (G.V i).tail (p.a i) 0 + G.budget i (p.a i)/p.lam) -
  G.M*S.gain i x (p.g i)

lemma quote_cont (i) : Continuous (S.quoteAt p i) := by
  unfold quoteAt; have := S.gain_cont i (p.g i); fun_prop

private lemma baseline (i) (l h : ℝ) :
    intg l h (fun t => (G.V i).c (p.hit i t)) +
      intg l (p.g i) (fun t => p.hit i t + p.slope G i t) * G.m i ≤
    p.T * (G.V i).tail (p.a i) 0 + G.budget i (p.a i) / p.lam +
    (p.g i-l)*(G.y i + G.M*G.c i) +
    (G.D (p.u i) - p.rent G i l)*G.m i := by
  have e : intg l (p.g i) (fun t => (G.V i).c (p.hit i t)) -
      intg l (p.g i) (fun t => (G.V i).p (p.hit i t)) =
        (p.g i-l)*(G.y i + G.M*G.c i) - G.m i * intg l (p.g i) (p.hit i) := by
    rw [← Abacus.sub]
    simp only [G.vpar]
    rw [Abacus.sub, intg_const,Abacus.mul]
  have rent : p.rent G i (p.g i) = G.D (p.u i) := by simp [Plan.rent,Plan.vel]
  rw [← intg_chain l (p.g i) h,Abacus.add,
    intg_deriv _ _ (p.slope_cont G i) (p.rent_deriv G i), rent]
  linarith only [e,p.vertical G i l h]

lemma monetize (i x) {l h} (hl : l ≤ -(S.rad x)) (hh : S.rad x ≤ h)
    (lo : l ≤ p.g i - p.T) (hi : p.g i + p.T ≤ h)
    (hm : G.M = 0 ∨ p.T = S.s ∧ |p.g i| ≤ S.k) :
    S.take p l h i x ≤ S.quoteAt p i x := by
  have taxb : G.M * (S.gain i x (p.g i) + (p.g i-l)*G.c i) ≤ intg l h (S.tax i x) := by
    rcases hm with e|⟨e,g⟩
    · rw [e, zero_mul]
      exact intg_nonneg (by linarith [p.hT]) (by fun_prop) (fun _ _ => S.tax_pos ..)
    · rw [e] at lo hi
      exact S.tax_estimate i x _ g hl lo hi
  let f t := p.hit i t + p.slope G i t
  have e : S.paid i x l h (p.g i) f =
      p.a i * S.bal i x (p.g i) + p.lam * S.cost i x (p.g i) p.T +
        (G.D.cross (p.u i) p.w * S.bal i x (p.g i) + 2*G.D p.w * S.cost i x (p.g i) 0) := by
    rw [show f = fun t =>
      p.a i + p.lam * soft (p.g i) p.T t +
      (G.D.cross (p.u i) p.w + 2*G.D p.w*(t-p.g i)) from rfl]
    rw [Abacus.add,Abacus.add,Abacus.add,S.paid_const i x hl hh,S.paid_const i x hl hh,
      Abacus.mul,Abacus.mul,S.paid_sub i x hl hh,S.paid_soft i x hl hh _ _ p.hT lo hi]
  unfold take quoteAt flow
  rw [Abacus.sub,Abacus.add, S.paid_eq i x l h (p.g i) f,e]
  dsimp only [f]
  linarith only [taxb,baseline (G := G) p i l h]

end Sweep

namespace Mist

variable (m : Mist (E × ℝ))

/-- Ignore price coordinate; value at x. -/
def blur (x : E) : Abacus E where
  read f := m.av (fun z => f (x+z.1))
  add _ _ := m.av.add ..
  mul _ _ := m.av.mul ..

/-- Likewise directional spatial derivative. -/
def partialX (x v : E) : Abacus E where
  read f := m.d (v,0) (fun z => f (x+z.1))
  add _ _ := (m.d _).add ..
  mul _ _ := (m.d _).mul ..

lemma blur_const (x c) : m.blur x (fun _ => c) = c := m.const _

lemma partial_scale (x) (c : ℝ) (v f) :
    m.partialX x (c • v) f = c * m.partialX x v f := by
  simpa [partialX,Prod.smul_mk] using m.d_smul c (v,0) (fun z => f (x+z.1))

lemma partial_zero (x f) : m.partialX x 0 f = 0 := by simpa using m.partial_scale x 0 0 f

end Mist

namespace Sweep

open Metric

variable (S : Sweep G) (p : Plan E n) (m : Mist (E × ℝ)) (x : E)

/-- Main smoothed moment inequality, for a fixed sweep. -/
theorem moment (hm : ∀ i, G.M = 0 ∨ p.T = S.s ∧ |p.g i| ≤ S.k) :
    m.blur x G.e ≤ ∑ i, (m.blur x (S.quoteAt p i) -
      m.partialX x (p.u i) (fun y => S.bal i y (p.g i)) -
      m.partialX x p.w (fun y => S.cost i y (p.g i) 0)) := by
  obtain ⟨l,h,d,avg⟩ := S.band p m x
  refine avg.trans (Finset.sum_le_sum ?_)
  intro i _
  have far (z : E × ℝ) (hz : z ∈ closedBall 0 m.r) :
      l i ≤ -(S.rad (x+z.1)) ∧ S.rad (x+z.1) ≤ h i := by
    have hzx : dist (x+z.1) x ≤ m.r := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (pair_fst z).trans (by simpa using hz)
    constructor
    · linarith [d.low i _ hzx,m.pos]
    · linarith [d.high i _ hzx,m.pos]
  have replace_d (v : E) {f g : E → ℝ} (cf : Continuous f) (cg : Continuous g) (c : ℝ)
      (he : ∀ y, l i ≤ -(S.rad y) → S.rad y ≤ h i → f y = g y + c) :
      m.partialX x v g = m.d (v,0) (fun z => f (x+z.1)) := by
    have e := (m.dc (v,0)).congr (f := fun z => f (x+z.1)) (g := fun z => g (x+z.1)+c)
      (by fun_prop) (by fun_prop) (fun z hz => he _ (far z hz).1 (far z hz).2)
    rw [e,Abacus.add,m.d_const,add_zero]
    rfl
  refine sub_le_sub (sub_le_sub ?_ ?_) ?_
  · change _ ≤ m.av (fun z => S.quoteAt p i (x+z.1))
    refine m.mono (by fun_prop) ((S.quote_cont p i).comp (by fun_prop))
      (fun z hz => S.monetize p i _ (far z hz).1 (far z hz).2 (d.bot i) (d.top i) (hm i))
  · refine (replace_d _ (f := fun y => intg (l i) (h i) (S.r i y))
      (by fun_prop) (by fun_prop) (intg (l i) (p.g i) (fun _ => 1)*G.m i) ?_).le
    intro y hl hh
    have e := S.paid_eq i y (l i) (h i) (p.g i) (fun _ => 1)
    simpa only [S.paid_const i y hl hh, one_mul] using e
  · refine (replace_d _ (f := fun y => intg (l i) (h i) (fun t => (t-p.g i)*S.r i y t))
      (by fun_prop) (by fun_prop) (intg (l i) (p.g i) (fun t => t-p.g i)*G.m i) ?_).le
    intro y hl hh
    rw [S.paid_eq i y (l i) (h i) (p.g i) (fun t => t-p.g i), S.paid_sub i y hl hh]
