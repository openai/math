module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TintBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Light
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Orbit
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-!
# Detecting common kernel chords

A common answer for arbitrarily-wide kernel cuts with a fixed positive-mass
profile, **without any height restriction**, forces a specialization among
the translates over its support (or arbitrarily close neighborhoods).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open Langlands

open Langlands.ArithmeticIntersections Arith Filter Topology
open scoped Langlands.Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

open Camp.Vat

abbrev Knell (l : t.Label G) (x y : s.D.Spec) (a : Profile G) : Prop :=
  Chord l (W := .all) (U := s.D.sub) x y a

variable [IntervalAPI] [TotalKit R] [T2Space G] [SecondCountableTopology G]
variable {x y : s.D.Spec} {a : Profile G}
include h

omit [T2Space G] [SecondCountableTopology G] in
private theorem knell_light_aux (k : Knell l x y a) (p : PointTest s.plate.H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b, Fresh l b → 0 < b.mass →
      light l x b p ≤ light l y b p + dist a b * C := by
  obtain ⟨C,hC,g⟩ := k.bound h.here p.f.range.quot
  refine ⟨_,div_nonneg hC p.pos.le,fun b fb pos => ?_⟩
  have e : s.band l y 0 b p.f.range.quot ≤ s.band l x 0 b p.f.range.quot + dist a b * C :=
    g pos ⟨h.here,h.here.lamp.valid.gzero (h.ok h.hasTape (h.fresh_ok' fb)),
           lt_add_of_pos_right _ one_pos⟩
  rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ p.pos]
  linarith only [e,h.light_add x p fb,h.light_add y p fb]

theorem knell_light (k : Knell l x y a) (ha : 0 < a.mass) {b} (fb : Fresh l b)
    (p : PointTest s.plate.H) :
    light l x b p ≤ light l y b p + 2 * dist a b := by
  obtain ⟨C,hC,g⟩ := h.knell_light_aux k p
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨c,fc,_,d⟩ := h.fresh_near a isClosed_univ (by simp)
    (min a.mass (ε/(C+2))) (by positivity)
  rw [lt_min_iff,lt_div_iff₀ (by positivity)] at d
  have m : a.mass ≤ dist a c + c.mass := by
    simpa only [Profile.dist_zero_right] using dist_triangle a c 0
  have e := h.light_le x p fb fc
  rw [dist_comm b c] at e
  linarith only [e,h.light_le y p fc fb,g _ fc (by linarith only [d.1,m]),d.2,
    dist_triangle c a b,dist_comm c a]

theorem knell_pinch [CampBudget] (k : Knell l x y a) (ha : 0 < a.mass)
    {V} (cv : IsClosed V) (hv : tsupport a ⊆ interior V) :
    ∃ z ∈ V, ∃ u ∈ V, s.D.actPoint u y ≤ s.D.actPoint z x := by
  by_contra! hx
  obtain ⟨b,fb,sb,d⟩ := h.fresh_near a cv hv (a.mass/5) (by positivity)
  have m : a.mass ≤ dist a b + b.mass := by
    simpa only [Profile.dist_zero_right] using dist_triangle a b 0
  have pos : 0 < b.mass := by linarith only [m,d,ha]
  have g := h.band.supported (h.band.zeroGrade (h.fresh_ok' fb)) (by simpa using pos)
  have sep : ∀ X ∈ s.bandSet x 0 b, ∀ Y ∈ s.bandSet y 0 b,
      ∃ p : PointTest s.plate.H, p.resp Y < p.resp X := by
    unfold Sample.bandSet
    rw [tsub_zero]
    rintro _ ⟨z,hz,rfl⟩ _ ⟨u,hu,rfl⟩
    exact Point.exists_resp_lt (hx z (sb hz) u (sb hu))
  have quarter : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨p,e,v⟩ := (g y).separate (s.compact_bandSet ..) (s.compact_bandSet ..)
    sep quarter _ quarter
  have u := (g x).high p _ e
  have q := h.knell_light k ha fb p
  unfold light at q
  linarith only [mul_le_mul_of_nonneg_left u pos.le,mul_le_mul_of_nonneg_left v pos.le,q,m,d]

variable [CampBudget]

theorem whisper (sep : s.D.Separated) {y : s.D.Pt} {K} (ck : IsCompact K)
    (eq : ∀ U, IsOpen U → K ⊆ U → ∃ a : Profile G,
      0 < a.mass ∧ Function.support a ⊆ U ∧ Knell l x y a) :
    ∃ z ∈ K, ∃ u ∈ K, s.D.actPoint z x = s.D.actPoint u y := by
  by_contra! ne
  have o : IsOpen {p : TimeGroup G × TimeGroup G | s.D.actPoint p.1 x ≠ s.D.actPoint p.2 y} :=
    isOpen_ne_fun (continuous_fst.actPoint s.D continuous_const)
      (continuous_snd.actPoint s.D continuous_const)
  obtain ⟨A,B,oa,ob,ka,kb,n⟩ := generalized_tube_lemma ck ck o
    (fun _ t => ne _ t.1 _ t.2)
  obtain ⟨V,ov,kv,sub⟩ := ck.exists_isOpen_closure_subset
    ((oa.inter ob).mem_nhdsSet.mpr (Set.subset_inter ka kb))
  obtain ⟨W,ow,kw,sub'⟩ := ck.exists_isOpen_closure_subset (ov.mem_nhdsSet.mpr kv)
  obtain ⟨a,m,r,k⟩ := eq W ow kw
  obtain ⟨z,zv,u,uv,le⟩ := h.knell_pinch k m isClosed_closure
    ((closure_mono r).trans (sub'.trans (interior_maximal subset_closure ov)))
  exact n (a := (z,u)) ⟨(sub zv).1,(sub uv).2⟩ (sep.maximal (u • y) _ le).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
