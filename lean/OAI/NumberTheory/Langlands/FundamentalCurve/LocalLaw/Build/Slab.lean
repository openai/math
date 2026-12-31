module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Locked

/-!
# Slice totals and slit height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}
variable {L : Type} [Lattice L] [Ranked L] [Window L] {o : L}
  {A : Label D I → Clip L} {z : Vec I} {E : Edges D I}

/-- A time-slice slit label. c is height times period. -/
structure Slab (p : Label D I) (t c : ℝ) : Prop where
  time_mem : t ∈ range (time : D → ℝ)
  pp : 0 < period D
  nn : 0 ≤ c
  dist : p.i ≠ p.j
  shape : p.f = (slice t).indicator (fun _ => c / period D)

variable {p : Label D I} {t c : ℝ} {F : Family D}

namespace Slab

variable (s : Slab p t c)
include s

theorem supp : tsupport p.f ⊆ slice t := by
  rw [s.shape]
  exact closure_minimal (support_indicator_subset ..) (compact_slice _).isClosed

theorem bound (x) : p.f x ≤ c/period D := by
  rw [s.shape]
  by_cases h : x ∈ slice t
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  exact div_nonneg s.nn s.pp.le

theorem on_slice {x} (h : time x = t) : p.f x = c/period D := by
  rw [s.shape,indicator_of_mem (show x ∈ slice t from h)]

theorem mass (F : Family D) : sizeMass p = c := by
  rw [sizeMass,s.shape,integral_indicator (compact_slice _).measurableSet,
    setIntegral_const,Measure.real,F.slice_volume s.pp s.time_mem,
    ENNReal.toReal_ofReal s.pp.le,smul_eq_mul,mul_div_cancel₀ _ s.pp.ne']

theorem rev : Slab p.rev (-t) (Real.exp t * c) where
  time_mem := by obtain ⟨x,rfl⟩ := s.time_mem; exact ⟨_,time_inv x⟩
  pp := s.pp
  nn := mul_nonneg (Real.exp_pos _).le s.nn
  dist := s.dist.symm
  shape := by
    ext x
    rw [Label.rev_f,checkTest,s.shape]
    by_cases h : x ∈ slice (-t)
    · have i : time x⁻¹ = t := by rw [time_inv,show time x = -t from h,neg_neg]
      rw [indicator_of_mem h,indicator_of_mem (show x⁻¹ ∈ slice t from i),scale,i]
      ring
    have i : x⁻¹ ∉ slice t := by simpa [slice,neg_eq_iff_eq_neg] using h
    rw [indicator_of_notMem i,indicator_of_notMem h,mul_zero]

theorem dose {a} (h : 0 ≤ a) : Slab (dose a p) t (a*c) where
  time_mem := s.time_mem
  pp := s.pp
  nn := mul_nonneg h s.nn
  dist := s.dist
  shape := by
    ext x
    rw [dose_f h, s.shape]
    by_cases k : x ∈ slice t <;> simp [k,mul_div_assoc]

theorem unique {q} (s' : Slab q t c) (i : p.i = q.i) (j : p.j = q.j) : p = q :=
  Label.ext i j (s.shape.trans s'.shape.symm)

end Slab

section

variable (F : Family D) (hp : 0 < period D) {i j : I} (d : i ≠ j)

/-- Slice label (negative c clipped to zero). -/
def slab (t c : ℝ) : Label D I :=
  let f := fun _ : D => max c 0 / period D
  have k := compact_slice (D := D) t
  have o := F.slice_open hp t
  let g := (slice t).indicator f
  Label.edge i j d g {
    continuous := continuous_const.indicator (by
      rw [isClopen_iff_frontier_eq_empty.mp ⟨k.isClosed,o⟩]
      simp)
    hasCompactSupport := .of_support_subset_isCompact k (support_indicator_subset ..)
    support := subset_univ _
    nonneg := indicator_nonneg (fun _ _ => div_nonneg (le_max_right ..) hp.le) }

@[simp] theorem slab_i : (slab F hp d t c).i = i := rfl
@[simp] theorem slab_j : (slab F hp d t c).j = j := rfl

theorem slab_spec (ht : t ∈ range (time : D → ℝ)) (hc : 0 ≤ c) :
    Slab (slab F hp d t c) t c :=
  ⟨ht,hp,hc,d,by simp [slab,Label.edge,max_eq_left hc]⟩

end

/-- Ordinary slice price. -/
def slicePrice (z : Vec I) (i j : I) (t : ℝ) := min (z i) (Real.exp t * z j)

namespace Listing

variable [Fintype I] (g : Listing F z o A)
include g

theorem lock_left (s : Slab p t c) (h : z p.i ≤ Real.exp t * z p.j) :
    Locked o (A p) (z p.i * c) := by
  rw [locked_iff (g.stationary p)]
  have e := g.slice_left s.dist s.pp s.supp h s.bound
  rwa [mul_div_cancel₀ _ s.pp.ne',avg_left (fun x hx => by
    rw [scale,show time x = t from s.supp hx]
    exact h),s.mass F] at e

theorem lock (s : Slab p t c) :
    Locked o (A p) (slicePrice z p.i p.j t * c) := by
  rcases le_total (z p.i) (Real.exp t * z p.j) with l | r
  · rw [slicePrice,min_eq_left l]
    exact g.lock_left s l
  rw [slicePrice,min_eq_right r,mul_comm _ (z _),mul_assoc]
  have e := g.lock_left s.rev (by
    rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
    exact r)
  exact fun a => ((g.rev p).fee a).symm.trans (e _)

end Listing

def plusPrice (z : Vec I) (extra : I → I → ℝ) (i j : I) (t : ℝ) :=
  slicePrice z i j t + if t = 0 then extra i j else 0

theorem Displays.totals (F : Family D) (hp : 0 < period D)
    (r : Displays o A z E) (g : Credible z E) {extra}
    (h : ∀ p t c, Slab p t c → Locked o (A p) (plusPrice z extra p.i p.j t * c)) :
    E.Totals z extra := by
  intro i j d x t ht
  obtain ⟨_,read⟩ := r
  let p := slab F hp d t (period D)
  have s : Slab p t (period D) := slab_spec F hp d ht hp.le
  have b := (read _ (Fits.all z hp p)).locked (h _ _ _ s) x
  rw [value_edge z E s.dist,Edges.score,s.shape,
    integral_indicator (compact_slice _).measurableSet,setIntegral_const,
    div_self hp.ne',smul_eq_mul,mul_one,mul_comm _ (period D)] at b
  have fin : E.S i j x (slice t) ≠ ⊤ :=
    ((g.localOn ..).fin (compact_slice _) (by
      rw [addresses_eq d,allowed_eq hp.ne']; exact subset_univ _)).ne
  exact (ENNReal.ofReal_toReal fin).symm.trans (congrArg ENNReal.ofReal b)

theorem Market.totals [Fintype I] (m : Market F z E) (hp : 0 < period D) :
    E.Totals z (fun _ _ => 0) :=
  let v := F.listing _ z _ wide
  (m.displays v).totals F hp m.toCredible (fun _ _ _ s => by simpa [plusPrice] using v.lock s)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
