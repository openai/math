module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Beam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.UnitSlope
public import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Raw input for producing beams; turning a tape by θ, hinge law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticIntersections Mixed Arith
open scoped _root_.NumberField

variable {p : Nat.Primes} {K : GField} {b : ℝ}

def ask (i : K.G) (π : 𝓞 K) (J : FBand b) (c : ℝ) : Request K :=
  ⟨i,π,J.lo,J.len,2*c,2*c,0⟩

variable {i : K.G} {π : 𝓞 K} {J : FBand b} {w c : ℝ}

lemma Fits.ask (h : Fits p K w J c) (i : K.G) (π : 𝓞 K) :
    (Disk.ask i π J c).Fits p w where
  step := Profile.Step.zero
  slope := mul_pos (by norm_num) h.pos
  taper := le_rfl
  len := J.len_pos
  short := h.short
  slack := by
    simp only [Disk.ask,Request.area,Profile.mass_zero,zero_add]
    exact h.slack

lemma ask_rate (p : Nat.Primes) (i : K.G) (π : 𝓞 K) (J : FBand b) (c : ℝ) :
    (ask i π J c).rate p = volts J (logPrime p) c := by
  simp only [Request.rate,ask,volts,FBand.lower,logPrime]; ring

variable {R : Arith} [R.Coherent] {X : R.Bundle}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}

def swing (J : FBand b) (c : ℝ) (x : ℝ → Z) (t : ℝ) :=
  shift (x (volts J t c)) (-volts J t c)

variable [MetricSpace Z]

structure Tape (Q : Prism X.Cut o) (P : Profile K.G → X.Cut) (I : Ink p Z)
    (i : K.G) (π : 𝓞 K) (ι : K →+* Cp p) (w : ℝ) (J : FBand b) (c : ℝ)
    (x : AinfC p → ℝ → Z) (r : ℤ → K.G → ℝ → Z) : Prop where
  zero (y) : x y 0 = o
  draws : Draws I (fun y => swing J c (x y))
  geo {y} : IsRoot y → IsGeoRay (x y)
  velocity {y} : IsRoot y →
    let m := 2*c * (J.len / K.d)
    displacement o (x y 1) = unitSlope (w - m) m 0
  close {y z t q} : IsRoot y → IsRoot z → 0 ≤ t → (ask i π J c).Close ι y z q →
    t ≤ (ask i π J c).rate p * q → x y t = x z t
  hit {y t k j q} : IsRoot y → 0 ≤ t → (ask i π J c).Hits ι k j y q →
    t ≤ (ask i π J c).rate p * q → x y t = r k j t
  blade (k j t) : 0 < t → Blade Q P p J c k j t (swing J c (r k j) t)

namespace Tape

open ArithmeticGeometry.Langlands Geometry.Langlands

open Filter _root_.Topology

variable {Q : Prism X.Cut o} {P : Profile K.G → X.Cut} {I : Ink p Z}
    {ι : K →+* Cp p} {x : AinfC p → ℝ → Z} {r : ℤ → K.G → ℝ → Z}
    (h : Tape Q P I i π ι w J c x r) (fit : Fits p K w J c)

include h

lemma left {y} (hy : IsRoot y) {t : ℝ} (ht : 0 < t) :
    Tendsto (x y) (𝓝[<] t) (𝓝 (x y t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh : Tendsto id (𝓝[<] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h0 := (hh.sub_const t).abs.mul_const (dist (x y 1) (x y 0))
  rw [sub_self,abs_zero,zero_mul] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact (h.geo hy hs.1.le ht.le).symm

include fit

lemma exact_move {k j y} (hy : IsRoot y)
    (he : ∀ q, (ask i π J c).Hits ι k j y q) {t} (ht : 0 ≤ t) :
    x y t = r k j t := by
  obtain ⟨q,hq⟩ := exists_rat_gt (t / volts J (logPrime p) c)
  apply h.hit hy ht (he q)
  rw [ask_rate]
  exact (div_le_iff₀' (volts_pos _ (logPrime_pos p) fit.pos)).mp hq.le

variable {C : Crown p K.G} {e : ℕ}

lemma atDepth [BoxBranchAPI] (s : Sheet C i ι π e)
    {j y t} (hy : IsRoot y) (hj : j ∈ C.tips) (ht : 0 < t)
    (hd : dist (theta p y) (C.root j) ≤ Real.exp (-t)) :
    x y (volts J t c) = r 0 j (volts J t c) := by
  obtain ⟨z,hz,he,hc⟩ := s.touch (r := ask i π J c) hj hy ht hd
  have hv := volts_pos J ht fit.pos
  rw [← h.exact_move fit hz he hv.le]
  refine tendsto_nhds_unique_of_eventuallyEq (h.left hy hv) (h.left hz hv) ?_
  have hp := logPrime_pos p
  have hvp := volts_pos J hp fit.pos
  filter_upwards [Ioo_mem_nhdsLT hv] with a ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hvp).mpr ha.2)
  have hq0 : (0:ℝ) < q := (div_pos ha.1 hvp).trans hq
  apply h.close hy hz ha.1.le (hc q (by exact_mod_cast hq0.le) _)
  · rw [ask_rate]; exact (div_le_iff₀' hvp).mp hq.le
  rw [← le_div_iff₀ hp]
  apply hq'.le.trans_eq
  apply (div_eq_div_iff hvp.ne' hp.ne').mpr
  unfold volts; ring

variable [BTMetric Z] [BT.Flat Z]

lemma hinge {d} (hd : 0 < d) {y} (hy : IsRoot y) :
    Hinge (volts J d c) (cash K J d c) (fun t => swing J c (x y) (d*t)) := by
  intro s t a hs ht ha
  rcases ht.eq_or_lt with rfl|ht
  · simp
  simp only [swing]
  rw [shift_shift,gap_shift_left,shift_shift,←callPayoff_displacement]
  have e z : volts J (d*z) c = volts J d c * z := by unfold volts; ring
  have hv := volts_pos J hd fit.pos
  rw [e s,e t,(h.geo hy).displacement_between (mul_nonneg hv.le hs)
    (mul_nonneg hv.le (hs.trans ht.le)),h.zero,h.velocity hy,← mul_sub]
  have hm : 0 ≤ 2*c * (J.len / K.d) := mul_nonneg
    (mul_nonneg (by norm_num) fit.pos.le) (div_nonneg J.len_pos.le (Nat.cast_nonneg _))
  unfold cash
  generalize volts J d c = v at hv ⊢
  have ht' := sub_pos.mpr ht
  have hv' := mul_pos hv ht'
  rw [show -(v*s) + -(-(v*t) + v*(a*(t-s))) = v*(t-s) - a*(v*(t-s)) by ring,
    unitSlope_call (sub_nonneg.mpr fit.slack.le) hm le_rfl hv',
    max_eq_right (sub_nonpos.mpr (mul_le_of_le_one_left hv'.le ha.2)),
    max_eq_left (mul_nonneg ha.1 hv'.le)]
  field_simp
  ring

lemma beam [BoxBranchAPI] (s : Sheet C i ι π e) {d f j}
    (hr : Rotor d C i ι π e f j) :
    Beam Q P C I J c d f j (fun k => swing J c (r 0 k)) (fun y => swing J c (x y)) where
  draws := h.draws
  anti hy := by
    intro u hu v _ huv
    rw [←gap_eq_zero]
    have ha : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    simpa using h.hinge fit zero_lt_one hy hu huv ha
  zero := by simp [swing,volts,h.zero]
  atDepth hy hk ht hd := by rw [swing,swing,h.atDepth fit s hy hk ht hd]
  blade := h.blade 0
  hinge hy := h.hinge fit hr.pos hy
  tip n t ht := by
    have e := h.exact_move fit (hr.tip n) (hr.hit (r := ask i π J c) s n)
      (volts_pos J ht fit.pos).le
    rw [swing,e]
    exact h.blade _ _ t ht

end Tape

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
