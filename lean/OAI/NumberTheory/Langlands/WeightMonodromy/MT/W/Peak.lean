module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Raw
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Tent

/-!
# Encoding tents

A tent has a shifted-list representation (quotation before imposing
floor on queries). Raising all rows in temperature together, then
peeling back down, recovers the intended profile from raw.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter
open scoped Classical

namespace Sheetlet

def union (s t : Sheetlet) : Sheetlet :=
  ⟨s.rows ∪ t.rows, let ⟨_,k,e⟩ := s.root; ⟨_,Finset.mem_union_left _ k,e⟩⟩

def map (s : Sheetlet) (f : Row → Row) (k : ∀ r, r.k = 0 → (f r).k = 0) : Sheetlet :=
  ⟨s.rows.image f, let ⟨_,h,e⟩ := s.root; ⟨_,Finset.mem_image_of_mem _ h, k _ e⟩⟩

lemma low_le (s : Sheetlet) (f : Row → Image) {r} (k : r ∈ s.rows) :
    s.low f ≤ f r := Finset.inf'_le _ k

lemma le_low (s : Sheetlet) (f : Row → Image) (x y) :
    y ≤ s.low f x ↔ ∀ r ∈ s.rows, y ≤ f r x := by
  rw [low,Finset.inf'_apply, Finset.le_inf'_iff]

end Sheetlet

def Row.quotation (p : ℕ) (r : Row) := r.f + rate (fee p r.k)

variable (p : ℕ)

def peak (s : Sheetlet) := s.low fun r => r.quotation p ⊔ 0

lemma le_peak (s : Sheetlet) (x y) :
    y ≤ peak p s x ↔ ∀ r ∈ s.rows, y ≤ max (r.quotation p x) 0 :=
  s.le_low _ x y

lemma peak_lone {f} (h : Beam f) : peak p (lone h) = f ⊔ 0 := by
  simp [peak,lone,Sheetlet.low,Row.quotation,fee,rate_zero]

lemma peak_add (s : Sheetlet) (r) :
    peak p (s.add r) = peak p s ⊓ (r.quotation p ⊔ 0) := by
  unfold peak Sheetlet.low
  simp only [Sheetlet.add]
  rw [Finset.inf'_insert s.ne,inf_comm]

lemma peak_union (s t : Sheetlet) :
    peak p (s.union t) = peak p s ⊓ peak p t :=
  Finset.inf'_union s.ne t.ne _

variable [Fact p.Prime]

lemma fee_tends : Tendsto (fee p) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (logp p)

private lemma sails_encode (s : Sheetlet) {f} (h : Sails f) :
    ∃ t, peak p t = peak p s ⊓ (f ⊔ 0) := by
  induction h generalizing s with
  | ramp h =>
    obtain ⟨k,b⟩ := ((fee_tends p).eventually h.beam).exists
    exact ⟨s.add ⟨k,_,b⟩,by rw [peak_add]; simp [Row.quotation]⟩
  | inf _ _ ih ik =>
    obtain ⟨u,hu⟩ := ih s
    obtain ⟨_,e⟩ := ik u
    exact ⟨_,e.trans (by rw [hu,inf_assoc,sup_inf_right])⟩

lemma Tent.encode {f} (h : Tent f) : ∃ s, peak p s = f := by
  obtain ⟨_,b,le⟩ := h.beam
  simpa only [peak_lone,sup_eq_left.mpr h.nn, inf_eq_right.mpr le] using
    sails_encode p (lone b) h.sails

lemma Beam.dim {f} (h : Beam f) :
    ∃ δ, 0 < δ ∧ ∀ x : Xi, x.1 ∈ arc → radius x < δ → f x ≤ 0 := by
  induction h with
  | @sharp u t hu ht =>
    obtain ⟨C,k⟩ := hu.tap.bound
    refine ⟨t / max C 1, by positivity,fun x a b => sub_nonpos.mpr ?_⟩
    exact ((le_abs_self _).trans (k _ a)).trans ((le_max_left C 1).trans
      ((le_div_iff₀' (radius_pos x)).mpr ((le_div_iff₀ (by positivity)).mp b.le)))
  | sup _ _ ih ik =>
    obtain ⟨a,ha,i⟩ := ih
    obtain ⟨b,hb,k⟩ := ik
    exact ⟨_,lt_min ha hb, fun _ t h => max_le (i _ t (lt_min_iff.mp h).1)
      (k _ t (lt_min_iff.mp h).2)⟩

def Row.heat (t : ℝ) (r : Row) : Row := ⟨r.k,_,r.beam.add t⟩

def Sheetlet.heat (t : ℝ) (s : Sheetlet) := s.map (Row.heat t) (fun _ => id)

omit [Fact p.Prime] in
lemma peel_jaw (s : Sheetlet) (t x y) :
    y ≤ peel t (jaw p (s.heat t)) x ↔
      ∀ r ∈ s.rows, y ≤ max (max (r.f x + t) 0 + rate (fee p r.k) x - t) 0 := by
  simp only [peel,le_max_iff,le_sub_iff_add_le,jaw,Sheetlet.le_low,
    Sheetlet.heat,Sheetlet.map,Finset.mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  by_cases h : y ≤ 0
  · simp [h]
  simp only [h,or_false]
  rfl

lemma Sheetlet.high (s : Sheetlet) :
    ∀ᶠ t in atTop, peel t (jaw p (s.heat t)) =ᵐ[rays] peak p s := by
  obtain ⟨r,k,e⟩ := s.root
  obtain ⟨δ,hδ,i⟩ := r.beam.dim
  filter_upwards [eventually_ge_atTop 0, (eventually_all_finite s.rows.finite_toSet).mpr
    (fun a _ => eventually_ge_atTop (fee p a.k / δ))] with t ht h
  filter_upwards [ae_rays] with x hx
  refine eq_of_forall_le_iff fun y => ?_
  rw [peel_jaw,le_peak]
  simp only [Row.quotation,Pi.add_apply]
  refine ⟨fun u a ha => ?_,fun v a ha => ?_⟩
  · by_cases l : radius x < δ
    · have := i x (arcOpen_subset_arc hx) l
      have j := u r k
      simp only [e,fee, Nat.cast_zero,zero_mul,rate_zero,Pi.zero_apply] at j
      grind
    · have : rate (fee p a.k) x ≤ t :=
        (div_le_div_of_nonneg_left (depthBudget_nonneg p a.k) hδ (not_lt.mp l)).trans (h a ha)
      have j := u a ha
      grind
  · have j := v a ha
    grind

omit [Fact p.Prime] in
lemma lit_congr (p) {f g} (e : f =ᵐ[rays] g) (R i) :
    lit p R f i =ᵐ[rays] lit p R g i := by
  filter_upwards [slide_congr (-(fee p i)) e] with x h
  simp only [lit_apply,spread,h]

omit [Fact p.Prime] in
lemma peak_cool (s : Sheetlet) (m : Row → Row) (k) (a : Image) (ha : 0 ≤ a)
    (h : ∀ r, (m r).quotation p = r.quotation p - a) :
    peak p (s.map m k) = (peak p s - a) ⊔ 0 := by
  ext x
  refine eq_of_forall_le_iff fun y => ?_
  simp only [le_peak,Sheetlet.map,Finset.mem_image,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,h,Pi.sub_apply,Pi.sup_apply,Pi.zero_apply,le_max_iff,le_sub_iff_add_le]
  have h : 0 ≤ a x := ha x
  by_cases u : y ≤ 0
  · simp [u]
  · have : ¬ y + a x ≤ 0 := by linarith
    simp [u,this]

omit [Fact p.Prime] in
lemma peak_peel (s : Sheetlet) {t} (ht : 0 ≤ t) :
    peak p (s.heat (-t)) = peel t (peak p s) :=
  peak_cool p s (Row.heat (-t)) _ (flat t) (fun _ => ht) (by
    intro r
    ext
    simp only [Row.quotation,Pi.sub_apply,Pi.add_apply,Row.heat,flat]
    ring)

lemma heat_twice (s : Sheetlet) (a b) :
    (s.heat a).heat b = s.heat (a+b) := by
  apply Sheetlet.ext
  simp only [Sheetlet.heat,Sheetlet.map,Finset.image_image]
  have e : Row.heat b ∘ Row.heat a = Row.heat (a+b) := by
    ext r
    simp [Row.heat,add_assoc,show flat (a+b) = flat a + flat b from rfl]
  rw [e]

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

