module

public import OAI.NumberTheory.Langlands.Base.LegMatch
public import OAI.NumberTheory.Langlands.BraidSupport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSqueeze
import OAI.NumberTheory.Langlands.Profile.ShadowBasic
import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Depth lower bound at an atom and vanishing off-pitch

Paper II, `fc:O10`. A continuous test covering the upper pressure
on two matched legs has depth at least the aperture.
-/

public section
namespace OAI.NumberTheory.Langlands

open Profile TimeGroup ArithmeticIntersections Set Multiplicative Filter Topology
open scoped ENNReal

namespace Profile

open Langlands

lemma inf_zero_of_upper {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G]
    {A C b : Profile G} (hb : b 1 = 0) (hcovers : b.Covers (upper A C)) :
    A ⊓ C = 0 := by
  ext z
  refine le_antisymm ?_ ((A ⊓ C).nonneg z)
  rw [inf_apply]
  by_contra! h
  change 0 < _ at h
  obtain ⟨ha,hc⟩ := lt_inf_iff.mp h
  have hm := hcovers _ ((mem_upper _ _).mpr ⟨_, shadow_mem ha, _, shadow_mem hc, rfl⟩)
  change scale z * (A z + C z) < b (z⁻¹ * z) at hm
  rw [inv_mul_cancel, hb] at hm
  exact (mul_pos (scale_pos _) (add_pos ha hc)).not_ge hm.le

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [MeasurableSpace G] [BorelSpace G]
omit [Group G] in
lemma eventually_leg_mem {x : ℝ} {g : G} {U : Set (TimeGroup G)}
    (h : U ∈ 𝓝 (ofAdd x, g)) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ p ∈ (openLeg x (x+d) g a).shadow, p.1 ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_id.ofAdd.prodMk (continuous_const (y := g))).continuousAt.preimage_mem_nhds h)
  filter_upwards [gt_mem_nhds hε] with d hd p hp
  obtain ⟨-, ⟨h₁,h₂⟩, h₃⟩ := le_of_mem_shadow_leg hp ha
  have ht : p.1.1.toAdd ∈ Metric.ball x ε :=
    Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact (sub_le_iff_le_add'.mpr h₂).trans_lt hd)
  have : (p.1.1, g) ∈ U := hball ht
  rwa [← h₃] at this

lemma exists_legs_upper {g : G} {x a c : ℝ} {b : Profile G} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : Continuous b) (hac : a+c < b (ofAdd x,g)) {L : ℝ} (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ d < L ∧
      b.Covers (upper (openLeg 0 d 1 a) (openLeg x (x+d) g c)) := by
  have hopen : IsOpen {p : TimeGroup G × TimeGroup G |
      scale p.1 * (a+c) < b (p.1⁻¹ * p.2)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    (hopen.mem_nhds (x := (1,(ofAdd x,g))) (by simpa using hac))
  refine Filter.Eventually.exists (f := 𝓝[>] 0) ?_
  filter_upwards [Ioo_mem_nhdsGT hL,
    mem_nhdsWithin_of_mem_nhds (eventually_leg_mem (x := 0) (g := 1) hU ha),
    mem_nhdsWithin_of_mem_nhds (eventually_leg_mem hV hc)]
    with d hd hA hC
  refine ⟨hd.1, hd.2, ?_⟩
  intro p hp
  obtain ⟨q,hq,r,hr,rfl⟩ := (mem_upper _ _).mp hp
  rw [zero_add] at hA
  have hm := hUV (a := (q.1, r.1)) ⟨hA _ hq, hC _ hr⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (le_of_mem_shadow_leg hq ha).1 (le_of_mem_shadow_leg hr hc).1)
    (scale_pos _).le) hm

end Profile
namespace Base.LegMatch

variable {B : Base} {F : GField} {L : ℝ} {t : Tape B.P L} {l : t.Label F.G}
  {p : Nat.Primes} {e : (B.prime p).Eval}

lemma width (hm : LegMatch l p e)
    {A C : Profile F.G} (hA : OpenStep A) (hC : OpenStep C) (h : A ⊓ C = 0)
    (x y : ℝ) :
    ∃ w : ℝ, x < w ∧ y < w ∧ l.BraidOK w 0 A C := by
  obtain ⟨w, hw⟩ := exists_gt (max x (max y ((0+C+A).mass)))
  obtain ⟨hx,hw₂⟩ := max_lt_iff.mp hw
  obtain ⟨hy,hb⟩ := max_lt_iff.mp hw₂
  exact ⟨w, hx, hy, hm.regular .zero, hm.regular hA, hm.regular hC, h, hb⟩

variable [Arith.TraceKit B.R] [IsCompactLie F.G]

lemma pitch_strict (hm : LegMatch l p e)
    (hlaw : (B.artin F).BraidLaw l) {x : ℝ} {g : F.G} {j : ℤ}
    (hx : x = j * logPrime p)
    (hj : j ≠ 0 ∨ g ≠ 1)
    {a c : ℝ} {b : Profile F.G} (ha : 0 < a) (hle : a ≤ c)
    (hb : b.ContactTest) (hac : a+c < b (ofAdd x, g)) :
    ENNReal.ofReal ((c-a) * (B.sector p e F).pitchWeight j g) ≤
      (B.artin F).contactDepth e b := by
  subst x
  have hc := ha.trans_le hle
  obtain ⟨d,hd,hd',hcovers⟩ := exists_legs_upper ha.le hc.le hb.continuous hac
    (lt_min (logPrime_pos p) hm.bandwidth)
  obtain ⟨w,hwa,hwc,hok⟩ := hm.width (.leg hd ha)
    (.leg (lt_add_of_pos_right _ hd) hc)
    (inf_zero_of_upper (image_eq_zero_of_notMem_tsupport hb.off) hcovers) (d*a) (d*c)
  exact hlaw.le_depth e hm.slots hb hok (hm.firm hok.left) (mass_openLeg_pos hd ha) hcovers
    (hm.matched hj ha hle hd hd' hwa hwc hok)
lemma pitch_lower (hm : LegMatch l p e)
    (hlaw : (B.artin F).BraidLaw l) {v : FinPlace F}
    (hv : B.sector p e F = v) (hp : v.p = p)
    {b : Profile F.G} (hb : b.ContactTest) (j : ℤ) (g : F.G) :
    ENNReal.ofReal (b (v.pitchPoint j g) * v.pitchWeight j g) ≤
      (B.artin F).contactDepth e b := by
  set u := b (v.pitchPoint j g)
  rcases (b.nonneg (v.pitchPoint j g)).eq_or_lt with h | h
  · change 0 = u at h
    simp [← h]
  change 0 < u at h
  have hj : j ≠ 0 ∨ g ≠ 1 := by
    by_contra! he
    simp only [u, v.pitchPoint_eq_one.mpr he, image_eq_zero_of_notMem_tsupport hb.off] at h
    exact lt_irrefl _ h
  have ht : Tendsto (fun a => ENNReal.ofReal ((u - 2*a-a) * v.pitchWeight j g))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (u * v.pitchWeight j g))) := by
    have hct : Continuous (fun a => ENNReal.ofReal ((u - 2*a-a) * v.pitchWeight j g)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun a => (u - 2*a-a) * v.pitchWeight j g))
    simpa using (hct.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (show 0 < u/3 from by positivity)] with a ha
  rcases ha with ⟨ha,ha'⟩
  rw [← hv]
  exact hm.pitch_strict hlaw (show j * logPrime v.p = _ by rw [hp]) hj ha
    (by linarith) hb (show _ < u from by linarith)

end Base.LegMatch
lemma closed_pitch (p : Nat.Primes) :
    IsClosed (range (fun j : ℤ => (j : ℝ) * logPrime p)) :=
  ((Homeomorph.mulRight₀ _ (logPrime_pos p).ne').isClosedEmbedding.comp
    Int.isClosedEmbedding_coe_real).isClosed_range

namespace Profile

lemma exists_legs_grow {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G] [Finite G]
    {z : TimeGroup G} {p : Nat.Primes}
    (hz : z.1.toAdd ∉ range (fun j : ℤ => (j : ℝ) * logPrime p))
    {L : ℝ} (hL : 0 < L) :
    ∃ d d' x : ℝ, 0 < d ∧ d < L ∧ 0 < d' ∧ d' < L ∧
    Price.Separated (logPrime p) 0 d x d' ∧
    let A := openLeg 0 d (1:G) 1
    let C := openLeg x (x+d') z.2 3
    A ⊓ C = 0 ∧
    ∃ b : Profile G, b.ContactTest ∧ 0 < b z ∧ C.Covers (grow A.shadow b.shadow) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ((closed_pitch p).isOpen_compl.mem_nhds hz)
  obtain ⟨d,hd,hd₀⟩ := exists_between (lt_min (by positivity : 0 < ε / 4)
    (by positivity : 0 < L/4))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd₀
  let x := z.1.toAdd - d
  have hsep : Price.Separated (logPrime p) 0 d x (4*d) := by
    rintro y ⟨hy,hy'⟩ j ⟨hj,hj'⟩
    unfold x at *
    have : j * logPrime p ∈ Metric.ball z.1.toAdd ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hball this ⟨j,rfl⟩
  refine ⟨d,4*d,x,hd,by linarith,by positivity,by linarith,hsep,?_,?_⟩
  · ext u
    rw [inf_apply]
    refine le_antisymm ?_ (le_inf (nonneg ..) (nonneg ..))
    by_contra! h
    obtain ⟨ha,hc⟩ := lt_inf_iff.mp h
    have ha : u ∈ legSet 0 d 1 :=
      by rw [← support_openLeg zero_lt_one]; exact ha.ne'
    have hc : u ∈ legSet x (x+4*d) z.2 :=
      by rw [← support_openLeg (c := 3) (by norm_num)]; exact hc.ne'
    exact hsep u.1.toAdd (by rw [zero_add]; exact Ioo_subset_Ioc_self ha.1)
      0 (by rw [Int.cast_zero, zero_mul, add_zero]; exact Ioo_subset_Ioc_self hc.1)
  let U := legSet x (x+2*d) z.2
  have hu : z ∈ U := ⟨⟨by unfold x; linarith,by unfold x; linarith⟩,rfl⟩
  have hne : (1 : TimeGroup G) ∉ ({z} : Set (TimeGroup G)) := by
    rintro (heq : 1 = z)
    subst z
    exact hz ⟨0,by simp⟩
  obtain ⟨b,hb,hle,hbz,hs⟩ := ContactTest.exists_bump isCompact_singleton hne
    (isOpen_legSet ..) (singleton_subset_iff.mpr hu)
  refine ⟨b,hb, (hbz z rfl).symm ▸ zero_lt_one, (covers_grow ..).mpr ?_⟩
  intro r hr q hq
  obtain ⟨hr₂,⟨hr₁,hr₁'⟩,hrg⟩ := le_of_mem_shadow_leg hr zero_le_one
  obtain ⟨⟨hq₁,hq₁'⟩,hqg⟩ := hs (fst_shadow _ hq)
  have hq₂ := (le_of_shadow _ hq hb.continuous.continuousAt).trans (hle _)
  have hm : r.1 * q.1 ∈ legSet x (x+4*d) z.2 := by
    constructor
    · change r.1.1.toAdd + q.1.1.toAdd ∈ Ioo x (x+4*d)
      constructor <;> linarith only [hr₁,hr₁',hq₁,hq₁',hd]
    · change r.1.2 * q.1.2 = _
      rw [hrg, one_mul]
      exact hqg
  rw [openLeg_of_mem hm (by norm_num)]
  have hq₂' : q.2 / scale r.1 ≤ 1 :=
    (div_le_one (scale_pos _)).mpr (hq₂.trans (Real.one_le_exp hr₁))
  linarith

end Profile
namespace Base.LegMatch

lemma support_pitch {B : Base} {F : GField} [IsCompactLie F.G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label F.G}
    {p : Nat.Primes} {e : (B.prime p).Eval}
    [Arith.TraceKit B.R]
    (hm : LegMatch l p e) (hlaw : (B.artin F).BraidLaw l)
    {z} (hz : z ∈ (B.artin F).depthSupport e) :
    z.1.toAdd ∈ range (fun j : ℤ => (j : ℝ) * logPrime p) := by
  by_contra hx
  obtain ⟨d,d',x,hd,hdL,hd',hdL',hsep,hdj,b,hb,hbz,hgrow⟩ :=
    exists_legs_grow hx (lt_min (logPrime_pos p) hm.bandwidth)
  obtain ⟨w,hw,hw',hac⟩ := hm.width
    (.leg hd zero_lt_one) (.leg (lt_add_of_pos_right _ hd') (by norm_num))
    hdj (d*1) (d'*3)
  apply (hz b hb hbz).not_ge
  rw [← ENNReal.ofReal_zero]
  apply hlaw.depth_le e hm.slots hb hac.left hac.right hac.left_lt (hm.firm hac.left)
      (mass_openLeg_pos hd zero_lt_one) hgrow
  apply iSup_le
  intro s
  apply ENNReal.ofReal_le_ofReal
  rcases le_total s 0 with hs | hs
  · exact e.trace_mono _ hs
  rw [hm.separated zero_lt_one (by norm_num : (0:ℝ)<3) hd hdL hd' hdL' hsep hw hw' hac s hs]
  exact e.trace_nonneg ..

end Base.LegMatch
end OAI.NumberTheory.Langlands
