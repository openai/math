module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.LabelCuts
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Family.QuoteLabels
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

/-!
# Tightness and mean at ordinary prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {L : Type} [Lattice L] [Ranked L] [Window L]

/-- A window displaying ordinary price quotes. -/
structure Listing (F : Family D) (z : Vec I) (o : L) (A : Label D I → Clip L) : Prop
    extends Valid o A where
  pay (l c) : (l.map A).prod.pay o c = F.quote z l c

variable {F : Family D} {z : Vec I} {o : L} {A : Label D I → Clip L}

/-- The prescribed edge mean (distinct vertices). -/
def avg (z : Vec I) (p : Label D I) := avgTest (z p.i) (z p.j) p.f

omit [Fintype I] in
theorem avg_int (a b : ℝ) (p : Label D I) :
    Integrable (fun x => min a (scale x * b) * p.f x) vol :=
  ((continuous_const.min (continuous_scale.mul continuous_const)).mul
    p.test.continuous).integrable_of_hasCompactSupport p.test.hasCompactSupport.mul_left

omit [Fintype I] in
theorem Plus.avg {p q r : Label D I} (h : Plus p q r) (z) :
    avg z r = avg z p + avg z q := by
  unfold Build.avg avgTest
  rw [h.li,h.lj,h.ri,h.rj,h.add,← integral_add (avg_int ..) (avg_int ..)]
  simp [mul_add]

omit [Fintype I] in
theorem avg_rev (F : Family D) (z) (p : Label D I) : avg z p.rev = avg z p := by
  have := F.inv
  unfold avg avgTest
  rw [← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Label.rev_i, Label.rev_j, Label.rev_f, checkTest, inv_inv, scale_inv,
    ← mul_assoc, min_mul_of_nonneg _ _ (scale_pos x).le]
  rw [mul_comm (z p.j),mul_right_comm _ (z p.i),inv_mul_cancel₀ (scale_pos x).ne',one_mul,min_comm]

omit [Fintype I] in
theorem avg_left {p : Label D I} (h : ∀ x ∈ tsupport p.f, z p.i ≤ scale x * z p.j) :
    avg z p = z p.i * sizeMass p := by
  unfold avg avgTest sizeMass
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp
  by_cases e : p.f x = 0
  · simp [e]
  · rw [min_eq_left (h _ (subset_tsupport _ e))]

namespace Listing

variable (g : Listing F z o A)
include g

theorem echo (p) (c) : (A p).pay o c = F.quote z [p] c := by
  simpa using g.pay [p] c

theorem tail {p} {a b} (h : ∀ c, b ≤ c → F.quote z [p] c = c-a) :
    Costs (A p) a ∧ (A p).TightAt o b := by
  have e (c) (hc : b ≤ c) : (A p).fee o c = a := by
    have k := (g.echo p c).trans (h c hc)
    rw [Clip.pay_eq] at k; exact sub_right_injective k
  exact ⟨.of_tail (g.stationary _) e,fun c hc => (e c hc).trans (e b le_rfl).symm⟩

theorem self {p : Label D I} (d : p.i = p.j) :
    Costs (A p) (z p.i * Family.depth p) ∧ (A p).TightAt o (z p.i * Family.depth p) :=
  g.tail (fun c hc => (F.quote_self p d z c).trans (max_eq_left (sub_nonneg.mpr hc)))

theorem left {p : Label D I} (d : p.i ≠ p.j)
    {K : Set D} (k : tsupport p.f ⊆ K)
    (h : ∀ x ∈ K, z p.i ≤ scale x * z p.j)
    {C m} (hc : 0 ≤ C) (s : F.raw.Bound K (z p.i / z p.j) C)
    (hm : ∀ x, p.f x ≤ m) :
    Costs (A p) (avg z p) ∧ (A p).TightAt o (z p.i * (C*m)) := by
  have hn := (p.test.nonneg 1).trans (hm 1)
  rw [avg_left (fun x e => h x (k e))]
  have a : F.Sized p (z p.i / z p.j) (C*m) := by
    intro _ _ w q e i
    exact s _ w.pos q e (i.symm ▸ k) m (i.symm ▸ hm)
  exact g.tail fun _ => F.quote_sized z a d (div_pos (z.pos _) (z.pos _))
    (mul_nonneg hc hn) (by rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (z.pos _).ne'])

theorem slice_left {p : Label D I} (d : p.i ≠ p.j)
    (hp : 0 < period D) {t} (k : tsupport p.f ⊆ slice t)
    (h : z p.i ≤ Real.exp t * z p.j) {m} (hm : ∀ x, p.f x ≤ m) :
    Costs (A p) (avg z p) ∧ (A p).TightAt o (z p.i * (period D*m)) :=
  g.left d k (fun x hx => by cases (show time x = t from hx); exact h) hp.le
    (F.good.bound_slice hp _ _ (div_pos (z.pos _) (z.pos _)) ((div_le_iff₀ (z.pos _)).mpr h)) hm

theorem strict {p : Label D I} (d : p.i ≠ p.j)
    (h : ∀ x ∈ tsupport p.f, z p.i < scale x * z p.j) :
    Costs (A p) (avg z p) := by
  obtain ⟨C,c,s⟩ := F.good.bound _ p.test.compact _ (div_pos (z.pos p.i) (z.pos p.j))
    (fun x e => (div_lt_iff₀ (z.pos _)).mpr (h x e))
  obtain ⟨m,k⟩ := p.test.hasCompactSupport.exists_bound_of_continuous p.test.continuous
  exact (g.left d Subset.rfl (fun x e => (h x e).le) c.le s (fun x => le_trans (le_abs_self _) (k x))).1

theorem strict_rev {p : Label D I} (d : p.i ≠ p.j)
    (h : ∀ x ∈ tsupport p.f, scale x * z p.j < z p.i) :
    Costs (A p) (avg z p) := by
  rw [← avg_rev F]
  refine Costs.of_same (g.strict d.symm ?_) (g.stationary _) (g.rev p).symm
  intro x hx
  have k := h _ (rev_supp p hx)
  rw [scale_inv, inv_mul_lt_iff₀ (scale_pos _)] at k
  exact k

/-- Ordinary edge means. -/
theorem edge {p : Label D I} (d : p.i ≠ p.j) (h : Fits z p) :
    Costs (A p) (avg z p) := by
  refine cut_induction p (fun q => Costs (A q) (avg z q)) ?_ ?_ ?_
  · intro q a b e
    exact g.strict (by rwa [a,b]) (fun _ k => (e k).elim)
  · intro q r s _ _ e u v
    rw [e.avg z]
    exact (u.mul v).of_same (g.stationary _) (g.toValid.same_mul _ _ _ e.li e.lj e.ri e.rj e.add)
  · intro x hx
    rcases lt_trichotomy (z p.i) (scale x * z p.j) with e | e | e
    · exact ⟨_, (isOpen_lt continuous_const (continuous_scale.mul continuous_const)).mem_nhds e,
        fun q a b k => g.strict (by rwa [a,b]) (by rw [a,b]; exact fun _ r => k r)⟩
    · have hp : 0 < period D := lt_of_le_of_ne' period_nonneg (by
        simpa [zone,d,allowed,e] using h hx)
      refine ⟨slice (time x), (F.slice_open hp _).mem_nhds rfl, fun q a b k => ?_⟩
      obtain ⟨m,l⟩ := q.test.hasCompactSupport.exists_bound_of_continuous q.test.continuous
      exact (g.slice_left (by rwa [a,b]) hp k (by rw [a,b]; exact e.le)
        (fun x => (le_abs_self _).trans (l x))).1
    · exact ⟨_, (isOpen_lt (continuous_scale.mul continuous_const) continuous_const).mem_nhds e,
        fun q a b k => g.strict_rev (by rwa [a,b]) (by rw [a,b]; exact fun _ r => k r)⟩

theorem tight {p : Label D I} (h : Fits z p) : (A p).Tight := by
  by_cases d : p.i = p.j
  · exact (g.self d).1.tight
  · exact (g.edge d h).tight

end Listing
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
