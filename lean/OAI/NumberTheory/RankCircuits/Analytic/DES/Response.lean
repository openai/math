module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Power
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Line

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally
open scoped Topology

/-- Low order plus high amplitudes distributed over a stroke. -/
def train (m : ℕ) (s : Stroke) (p : ℝ → ℝ) (i : ℝ) :=
  if i = 0 then (m:ℝ) else p i * s.wt i

def strike (s : Stroke) (p : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∑ i ∈ s.times, p i * s.wt i * tone (-u) i

lemma strike_offset (s : Stroke) (p : ℝ → ℝ) (b u : ℝ) :
    strike s (fun i => p i + b) u = strike s p u + b * s.probe (-u) := by
  unfold strike Stroke.probe
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_add,add_mul,add_mul,mul_assoc (b:ℂ)]

lemma strike_bound (s : Stroke) {p : ℝ → ℝ} {B : ℝ} (bound : ∀ i, |p i| ≤ B) (u) :
    ‖strike s p u‖ ≤ B := by
  apply (norm_sum_le ..).trans
  nth_rw 1 [← mul_one B, ← s.total]
  focus_sum +ae
  intro i hi
  rw [norm_mul,norm_mul,norm_tone,mul_one,Complex.norm_real,Complex.norm_real]
  cash [s.nn i hi,bound i]

/-- Residual waveform after modulation with coefficients z. -/
def residual (A : Band) (m : ℕ) (z : ℝ → ℂ) (u : ℝ) :=
  m * flash A (center u) + z u * flash refBand (center u)


variable {A : Band} {m : ℕ} {p : ℝ → ℝ} {s : Stroke} {D L B : ℝ}

lemma shelf_center (sh : Shelf D A) (u : ℝ) : ‖flash A (center u)‖ ≤ 2*D :=
  sh.norm_flash (by change (0:ℝ)<1/2; cash) (by change (1:ℝ)/2<1; cash)

lemma residual_bound (sh : Shelf D A) {z : ℝ → ℂ} {u : ℝ} (hz : ‖z u‖ ≤ B) (m : ℕ) :
    ‖residual A m z u‖ ≤ m * (2*D) + B * (2*D) := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul, Complex.norm_natCast]
  have := (norm_nonneg _).trans hz
  gcongr
  · exact shelf_center sh u
  · exact shelf_center (shelf_ref sh.large) u

lemma train_chord (A : Band) (m : ℕ) (p : ℝ → ℝ) (g : Gaps L s.times) (u : ℝ) :
    chord A s.times (train m s p) u = residual A m (strike s p) u := by
  rw [chord,Finset.sum_insert g.no,train,ite_eq_left rfl,sound_zero,residual,
    Complex.ofReal_natCast,strike,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have ne := (g.pos i hi).ne'
  rw [train,ite_eq_right ne,Complex.ofReal_mul,sound,exactBand,ite_eq_right ne]
  ac_rfl

lemma train_amount (ready : s.Ready L B) (hp : ∀ i, p i ∈ Set.Icc 1 B) (low : 0 < m) :
    Amount (m + B) s.times m (train m s p) := by
  have hi (i) (h : i ∈ s.times) :
      s.wt i ≤ train m s p i ∧ train m s p i ≤ B * s.wt i := by
    rw [train,ite_eq_right (ready.1.pos i h).ne']
    constructor <;> cash [s.nn i h,(hp i).1,(hp i).2]
  refine ⟨low,ite_eq_left rfl,fun i h =>
    ⟨(ready.2 i h).1.trans (hi i h).1,(hi i h).2.trans (ready.2 i h).2⟩, ?_⟩
  rw [Finset.sum_insert ready.1.no, train, ite_eq_left rfl]
  apply add_le_add le_rfl
  nth_rw 1 [← mul_one B,← s.total]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h => (hi i h).2

lemma train_fee (m : ℕ) (g : Gaps L s.times) (bound : ∀ i, |p i| ≤ B) :
    energyFee s.times (train m s p) ≤ B^2 * energyFee s.times s.wt := by
  unfold energyFee
  focus_sum +ae
  intro i hi
  rw [train,ite_eq_right (g.pos i hi).ne',mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by cash [bound i]) (by cash [g.pos i hi])

variable {K : Type} [Field K] [NumberField K] {z : ℝ → ℂ}

lemma Wash.power_limit [IsGalois ℚ K] (w : Wash L B) (rh : RH K)
    (sh : Shelf D A) (m : ℕ) {R : ℝ} (bound : ∀ i, |p i| ≤ R)
    (lim : ∀ v : Spectrum K,
      Tendsto (fun n => strike (w.stroke n) p v.z.im) atTop (𝓝 (z v.z.im))) :
    Tendsto (fun n => power K A (w.stroke n).times (train m (w.stroke n) p)) atTop
      (𝓝 (energy K (residual A m z))) := by
  have t : Tendsto (fun n => energy K (residual A m (strike (w.stroke n) p))) atTop
      (𝓝 (energy K (residual A m z))) :=
    energy_limit K (Eventually.of_forall fun n u =>
      residual_bound sh (strike_bound _ bound u) m)
      (fun v => ((lim v).mul_const _).const_add _)
  apply t.congr'
  filter_upwards [w.ready] with n h
  rw [power_eq rh, funext (train_chord A m p h.1)]

def tint (p q : ℝ → ℝ) (i : ℝ) := if i = 0 then 1 else p i / q i

lemma tint_train (s : Stroke) (m : ℕ) (p : ℝ → ℝ) {q} (hq : ∀ i, 0 < q i) :
    tint p q * train m s q = train m s p := by
  funext i
  rw [Pi.mul_apply,tint,train,train]
  split
  · rw [one_mul]
  · rw [← mul_assoc,div_mul_cancel₀ _ (hq i).ne']

lemma background (K : Type) [Field K] [NumberField K] {R : ℝ}
    (bound : ∀ i, |p i| ≤ R) :
    ∃ B b : ℝ, 0 < B ∧ (∀ i, p i + b ∈ Set.Icc 1 B) ∧
      ∀ i, Hue K (tint p (fun j => p j + b) i) := by
  have r : 0 ≤ R := by cash [bound 0]
  have d1 := one_d K
  let b := 1 + (d K + 1)*R
  have amp (i) : p i + b ∈ Set.Icc 1 (b + R) :=
    ⟨by cash [bound i], by cash [bound i]⟩
  refine ⟨_,b,?_,amp,?_⟩
  · cash
  intro i
  unfold tint
  split
  · exact hue_one K
  have pos : 0 < p i + b := by cash [(amp i).1]
  constructor
  · rw [le_div_iff₀ pos, neg_mul, neg_le, le_inv_mul_iff₀ (by cash)]
    cash [bound i]
  · rw [div_le_one pos]
    cash

attribute [local instance] ratGal

theorem Shadow.response [IsGalois ℚ K] {H R : ℝ} (shadow : Shadow K D A m H)
    (bound : ∀ i, |p i| ≤ R)
    (lim : ∀ {L B} (w : Wash L B) u, Tendsto (fun n => strike (w.stroke n) p u) atTop (𝓝 (z u))) :
    0 ≤ 2*H + energy K (residual A m z) := by
  obtain ⟨B,b,hB,amp,hue⟩ := background K bound
  let q (i) := p i + b
  have pos (i) : 0 < q i := zero_lt_one.trans_le (amp i).1
  have qb (i) : |q i| ≤ B := (abs_of_pos (pos i)).trans_le (amp i).2
  obtain ⟨rat,rh⟩ := shadow.line
  apply le_of_forall_pos_le_add
  intro η he
  obtain ⟨C,L,hc,hl,test⟩ := shadow.law (m+B) (η/2) (by cash) (by cash)
  obtain ⟨w⟩ := wash hl B
  have qlim (v : Spectrum ℚ) :
      Tendsto (fun n => strike (w.stroke n) q v.z.im) atTop (𝓝 (z v.z.im)) := by
    unfold q
    simp_rw [strike_offset]
    have pr := w.probe (-v.z.im)
    rw [ite_eq_right (neg_ne_zero.mpr (rat_frequency_ne v))] at pr
    simpa only [mul_zero,add_zero] using (lim w _).add (pr.const_mul (b:ℂ))

  have diff := (w.power_limit (z := z) rat shadow.shelf m qb qlim).sub
    (w.power_limit (z := z) rat shadow.shelf m bound (fun _ => lim w _))
  have total := (w.power_limit (z := z) rh shadow.shelf m bound (fun _ => lim w _)).add
    (diff.add (w.fee.const_mul (2*C*B^2)))
  rw [sub_self,mul_zero,add_zero,add_zero] at total
  apply ge_of_tendsto ((total.const_add (2*H)).add_const η)
  filter_upwards [w.ready] with n ready
  have amount := train_amount (p := q) ready amp shadow.low
  specialize test ready.1 (.inr ⟨rat,rh⟩) amount (tint p q) (fun i _ => hue i)
  have pw := power_bound rat rh A (w.stroke n).times _ (tint p q)
    (fun i _ => hue i) (ite_eq_left rfl) amount.low
  rw [tint_train _ _ _ pos] at pw
  cash only [pw,test,hc,train_fee m ready.1 qb]

open scoped ComplexConjugate

lemma emitter (s : Finset ℝ) (symm : ∀ u ∈ s, -u ∈ s)
    (c : ℝ → ℂ) (neg : ∀ u, c (-u) = conj (c u)) :
    ∃ (R : ℝ) (p : ℝ → ℝ), (∀ i, |p i| ≤ R) ∧
      ∀ {L B} (w : Wash L B) u, Tendsto (fun n => strike (w.stroke n) p u) atTop
        (𝓝 (if u ∈ s then c u else 0)) := by
  let f (i : ℝ) := ∑ u ∈ s, c u * tone u i
  let p (i : ℝ) := (f i).re
  have eq (i) : (p i : ℂ) = f i := by
    apply Complex.conj_eq_iff_re.mp
    unfold f
    rw [map_sum]
    exact Finset.sum_nbij' (fun u => -u) (fun u => -u) symm symm
      (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun u _ => by rw [map_mul,neg,tone_neg])
  refine ⟨∑ u ∈ s, ‖c u‖, p, ?_, ?_⟩
  · intro i
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_sum_le ..).trans
    simp [norm_tone]
  intro L B w u
  have dec (a : Stroke) :
      strike a p u = ∑ v ∈ s, c v * a.probe (v-u) := by
    simp_rw [strike, eq, f, Finset.sum_mul, Stroke.probe, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [sub_eq_add_neg, tone_add]; ac_rfl
  simp_rw [dec]
  have t := tendsto_finsetSum s (fun v _ => (w.probe (v-u)).const_mul (c v))
  simpa [sub_eq_zero,mul_ite] using t

theorem Shadow.resolve [IsGalois ℚ K] {H : ℝ} (shadow : Shadow K D A m H) : 0 ≤ H := by
  let c (u) := -(m * flash A (center u)) / flash refBand (center u)
  have neg (u) : c (-u) = conj (c u) := by
    simp [c,center_neg,flash_conj]
  let sweep (s : Finset ℝ) := s ∪ s.image (fun u => -u)
  have symm (s) (u) (h : u ∈ sweep s) : -u ∈ sweep s := by
    apply Finset.mem_union.mpr
    rcases Finset.mem_union.mp h with h|h
    · exact .inr (Finset.mem_image_of_mem _ h)
    · obtain ⟨v,vh,rfl⟩ := Finset.mem_image.mp h
      exact .inl (by rwa [neg_neg])
  let z (s : Finset ℝ) u := if u ∈ sweep s then c u else 0
  have kill (s) (u) (h : u ∈ sweep s) : residual A m (z s) u = 0 := by
    simp only [residual,z,ite_eq_left h,c, div_mul_cancel₀ _ (flash_center_ne _ _),
      add_neg_cancel]
  have lim (w : Spectrum K) :
      Tendsto (fun s => residual A m (z s) w.z.im) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_finset_mem_atTop w.z.im] with s hs
    exact (kill s _ (Finset.mem_union_left _ hs)).symm
  have cost (s u) : ‖residual A m (z s) u‖ ≤ m * (2*D) + 0 * (2*D) := by
    by_cases h : u ∈ sweep s
    · rw [kill s u h, norm_zero]
      cash [shadow.shelf.large]
    · exact residual_bound shadow.shelf (by simp [z,h]) m
  have e := energy_limit K (Eventually.of_forall cost) (z := fun _ => 0) lim
  rw [energy_zero] at e
  have nn : 0 ≤ 2*H + 0 := by
    apply ge_of_tendsto' (e.const_add _)
    intro s
    obtain ⟨R,p,bound,emit⟩ := emitter (sweep s) (symm s) c neg
    exact shadow.response bound emit
  cash

variable [Spectrum.WAPI]
    {F : Type} [Field F] [NumberField F] {S : Scene}

theorem destruction (P : Setup F S) [Laws P] [Harvest P] [Rebates P] :
    Destruction P where
  caps := caps P
  eliminate ι coarse := by
    have h := fade coarse
    obtain ⟨_,_,_,_,shadow⟩ := h.shadow coarse
    exact ⟨h.close (fun _ _ _ _ => Shadow.resolve), effective shadow.line.1⟩

end OAI.NumberTheory.RankCircuits.DES
