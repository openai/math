module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Path
import OAI.ArithmeticGeometry.Langlands.SharpChart.Sharp
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Continuous proxies for sharp polynomial values

On classical points of the unit disk, consider the absolute value of a
polynomial evaluated on the sharp. At any positive cutoff we can model
this by a continuous function on the line, agreeing up to max with that
cutoff, with harmonic log off its zeros. Use the sharp product formula
for each linear factor.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open BLine Topology Filter Real
variable {p : Nat.Primes}

structure Magnitude (f : Paper p → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  cont : Continuous f
  harm {x} : f x ≠ 0 → HarmAt x (fun z => log (f (pt z)))

namespace Magnitude

variable {f g : Paper p → ℝ}

lemma const {c : ℝ} (h : 0 ≤ c) : Magnitude (p := p) (fun _ => c) :=
  ⟨fun _ => h,continuous_const,fun _ => harmAt_const _⟩

lemma mul (hf : Magnitude f) (hg : Magnitude g) : Magnitude (fun x => f x * g x) where
  nonneg x := mul_nonneg (hf.nonneg x) (hg.nonneg x)
  cont := hf.cont.mul hg.cont
  harm {x} hx := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
    apply ((hf.harm h₁).add (hg.harm h₂)).congr
    filter_upwards [x.tendsto_pt_cn (hf.cont.continuousAt.eventually_ne h₁),
      x.tendsto_pt_cn (hg.cont.continuousAt.eventually_ne h₂)] with z hz hz'
    exact (log_mul hz hz').symm

lemma prod {ι : Type} {e : ι → Paper p → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Magnitude (e i)) : Magnitude (fun x => ∏ i ∈ s, e i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (p := p) zero_le_one
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

lemma eval (a : Ground p) : Magnitude (fun x => x a) :=
  ⟨fun x => x.nonneg a,continuous_eval _,fun hx => harmAt_log_dist
    (lt_of_le_of_ne (BLine.nonneg ..) hx.symm)⟩

lemma rpow (hf : Magnitude f) {r : ℝ} (hr : 0 < r) : Magnitude (fun x => f x ^ r) where
  nonneg x := rpow_nonneg (hf.nonneg x) _
  cont := hf.cont.rpow_const (fun _ => Or.inr hr.le)
  harm {x} hx := by
    have h : f x ≠ 0 := fun he => hx (he ▸ zero_rpow hr.ne')
    apply ((hf.harm h).const_mul r).congr
    filter_upwards [x.tendsto_pt_cn (hf.cont.continuousAt.eventually_ne h)] with z hz
    exact (log_rpow (lt_of_le_of_ne (hf.nonneg _) hz.symm) r).symm

end Magnitude

/-- Equality through a positive cap. -/
def Cap (c a b : ℝ) : Prop := max c a = max c b

namespace Cap

variable {a b c d s t : ℝ}

lemma symm (h : Cap c a b) : Cap c b a := Eq.symm h

lemma trans (h : Cap c a b) (h' : Cap c b s) : Cap c a s := Eq.trans h h'

lemma mono (h : Cap c a b) (hcd : c ≤ d) : Cap d a b := by
  unfold Cap at *
  rw [←max_eq_left hcd, max_assoc, max_assoc, h]

lemma eq (h : Cap c a b) (ha : c < a) : a = b := by
  unfold Cap at h
  rcases le_total c b with hb | hb
  · rwa [max_eq_right ha.le,max_eq_right hb] at h
  rw [max_eq_right ha.le,max_eq_left hb] at h
  exact (ha.ne' h).elim

lemma le (h : Cap c a b) (hc : c ≤ d) (hb : b ≤ d) : a ≤ d :=
  (le_max_right ..).trans (Eq.trans_le h (max_le hc hb))

lemma mul_const (h : Cap c a b) (hs : 0 ≤ s) (hd : c * s ≤ d) : Cap d (a*s) (b*s) := by
  refine mono ?_ hd
  unfold Cap at *
  rw [←max_mul_of_nonneg _ _ hs,←max_mul_of_nonneg _ _ hs,h]

lemma const_mul (h : Cap c a b) (hs : 0 ≤ s) (hd : c * s ≤ d) : Cap d (s*a) (s*b) := by
  rw [mul_comm s a,mul_comm s b]
  exact h.mul_const hs hd

end Cap

def HasProxy (u : Ground p → ℝ) : Prop :=
  ∀ ⦃c⦄, 0 < c → ∃ f, Magnitude f ∧ ∀ z, ‖z‖ ≤ 1 → Cap c (u z) (f (pt z))

private def chart (p : Nat.Primes) : SharpChart p (Cp p) where
  eval := Ainf.theta p (Cp p)
  norm_teich x := by
    rw [Ainf.theta_teichmuller]
    exact Tilt.norm_sharp x.val

private lemma chart_sharp (x : unitBall (Ground p)) :
    (chart p).sharp x = x.val.sharp := by
  change ((Ainf.theta p (Cp p) (WittVector.teichmuller p x)).val) = _
  rw [Ainf.theta_teichmuller]
  rfl

private lemma chart_surj (w : Cp p) (hw : ‖w‖ ≤ 1) : ∃ x, (chart p).sharp x = w := by
  obtain ⟨x,rfl⟩ := exists_sharp p w
  rw [Tilt.norm_sharp] at hw
  exact ⟨⟨x,hw⟩,chart_sharp _⟩

lemma proxy_linear (w : Cp p) : HasProxy (fun z => ‖z.sharp - w‖) := by
  intro c hc
  rcases lt_or_ge 1 ‖w‖ with hw|hw
  · refine ⟨_,Magnitude.const (norm_nonneg w),fun z hz => ?_⟩
    have hl : dist z.sharp 0 < dist 0 w := by simpa using hz.trans_lt hw
    dsimp only
    rw [←dist_eq_norm_sub,IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ hl.ne,
      max_eq_right hl.le,dist_zero_left]
    rfl
  have hn : ‖(p.val : Cp p)‖ < 1 := by
    rw [←map_natCast (algebraMap ℚ_[p.val] (Cp p)),norm_algebraMap,norm_one,mul_one,Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hc hn
  have hr : 0 < ((p.val : ℝ)^N)⁻¹ := by have := p.property.pos; positivity
  obtain ⟨ε,hε⟩ := (chart p).exists_epsilon (by exact_mod_cast p.property.ne_zero) chart_surj
  obtain ⟨y,rfl⟩ := chart_surj w hw
  let P (x : Paper p) := ∏ i : Fin (p.val^N), x (ε^i.val * y).val
  have hm : Magnitude P := Magnitude.prod _ fun _ _ => Magnitude.eval _
  refine ⟨_, hm.rpow hr,fun z hz => ?_⟩
  have hNc : ‖(p.val : Cp p)‖ ^ (N+1) ≤ c := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) hn.le).trans hN.le
  refine Cap.mono ?_ hNc
  have h := (chart p).max_norm_sub hε N ⟨z,hz⟩ y
  rw [chart_sharp] at h
  simp only [P,pt_apply,dist_eq_norm_sub]
  exact h

lemma HasProxy.times_linear {u} (hu : HasProxy u) (w : Cp p) :
    HasProxy (p := p) (fun z => ‖z.sharp - w‖ * u z) := by
  intro c hc
  have ha : 0 < 1 + ‖w‖ := by positivity
  obtain ⟨f,hf,hfu⟩ := hu (div_pos hc ha)
  obtain ⟨b,hb⟩ := (compact_eval_le 0 1).bddAbove_image hf.cont.continuousOn
  have hb' : 0 < max 1 b := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨g,hg,hgl⟩ := proxy_linear w (div_pos hc hb')
  refine ⟨_,hg.mul hf,fun z hz => ?_⟩
  refine Cap.trans ((hfu z hz).const_mul (norm_nonneg _) ?_)
    ((hgl z hz).mul_const (hf.nonneg _) ?_)
  · rw [div_mul_eq_mul_div,div_le_iff₀ ha]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine (norm_sub_le ..).trans ?_
    rw [Tilt.norm_sharp]
    gcongr
  · rw [div_mul_eq_mul_div,div_le_iff₀ hb']
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact le_max_of_le_right (hb ⟨pt z, by simpa using hz, rfl⟩)

lemma proxy_poly (F : Polynomial (Cp p)) : HasProxy (fun z => ‖F.eval z.sharp‖) := by
  simp only [(IsAlgClosed.splits F).eval_eq_prod_roots]
  generalize F.roots = s
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one]
    exact fun _ _ => ⟨_,Magnitude.const (norm_nonneg _),fun z _ => rfl⟩
  | cons w _ ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,mul_left_comm F.leadingCoeff (_ - w)]
    simpa only [norm_mul] using ih.times_linear w

lemma proxy_dist (F : Polynomial (Cp p)) (a : Cp p) :
    HasProxy (fun z => dist (F.eval z.sharp) a) := by
  simpa only [dist_eq_norm_sub, Polynomial.eval_sub, Polynomial.eval_C]
    using proxy_poly (F - Polynomial.C a)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
