module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor.Peak
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor.SonarSplit
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Detection by translates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y Z : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {w x y c : ℝ}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "B" w:arg => C.tensor (t.T w)
local notation:max "P₀" => Port.tape (L := L)
local notation:max "J" w:arg f:arg => jet l m Port.tape w f C
local notation:max "D" w:arg f:arg => Port.D Port.tape l w f C
local notation:max "Γ" w:arg => KernelSource.sections (jetSource l) m w C


open Profile

omit h [Ambient R] [CompactSpace G] in
private theorem divide (Q : Profile G → Prop) (cap : ∀ x, f x ≤ c)
    {U} (hU : U ∈ 𝓝 (1 : TimeGroup G))
    (union : ∀ a b, a ⊔ b ≤ f → a ⊓ b = 0 → Q a → Q b → Q (a ⊔ b))
    (thin : ∀ g ≤ f, ∀ z, g.Thin U c z → Q g) : Q f := by
  let K (S : Set (TimeGroup G)) := ∃ T, S ⊆ T ∧ MeasurableSet T ∧
    ∀ g ≤ f, Function.support g ⊆ T → Q g
  have near (z : TimeGroup G) : ∃ T ∈ 𝓝 z, K T := by
    have k : {x | x * z⁻¹ ∈ U} ∈ 𝓝 z :=
      (continuous_id.mul continuous_const).continuousAt (by simpa using hU)
    obtain ⟨T,sub,o,mem⟩ := mem_nhds_iff.mp k
    exact ⟨T,o.mem_nhds mem,T,le_rfl,o.measurableSet,fun g le sup =>
      thin _ le z ⟨sup.trans sub,fun x => (le x).trans (cap x)⟩⟩
  have mono {S T} (le : S ⊆ T) : K T → K S :=
    fun ⟨_,i,o,q⟩ => ⟨_,le.trans i,o,q⟩
  suffices K (tsupport f) from
    let ⟨_,i,_,q⟩ := this
    q f le_rfl ((subset_tsupport _).trans i)
  refine f.hasCompactSupport.induction_on (p := K) ?_ (@mono) ?_ ?_
  · obtain ⟨_,_,q⟩ := near 1
    exact mono (Set.empty_subset _) q
  · rintro _ _ ⟨S,i,o,q⟩ ⟨T,j,t,q'⟩
    refine ⟨_,Set.union_subset_union i j,o.union t,fun g le sup => ?_⟩
    have eq : g.restrict o ⊔ g.restrict o.compl = g := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    have disj : g.restrict o ⊓ g.restrict o.compl = 0 := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    have b := eq.le.trans le
    rw [← eq]
    refine union _ _ b disj (q _ (le_sup_left.trans b) ?_)
      (q' _ (le_sup_right.trans b) ?_)
    · simp
    · intro x hx
      rw [coe_restrict, Set.support_indicator] at hx
      exact (sup hx.2).resolve_left hx.1
  · intro z _
    obtain ⟨_,o,q⟩ := near z
    exact ⟨_,mem_nhdsWithin_of_mem_nhds o,q⟩

variable {ε : ℝ}

theorem tone (hy : m.Core C Y) (pos : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧ ∀ {w f z}, (P₀).Fits w f →
      f.Thin U c z → dist (J w f Y) ((tRight ((P₀).S t w).gen).sub (m.act C z Y) ⊔ D w f)
        ≤ t.mult * f.mass * ε := by
  obtain ⟨_,u,_,hc,k⟩ := h.laws.thin hy _ pos
  refine ⟨_,u,_,hc,fun {w f z} fit tn => ?_⟩
  have q := k (a := 0) (z := z) bot_le fit (by rwa [tsub_zero])
  rwa [h.laws.layer_zero fit.valid,h.laws.D_zero fit.valid,grCut,inf_top_eq,tsub_zero] at q

variable [SpCylAPI]

theorem tone_pair (hy : m.Core C Y) (hz : m.Core C Z) (pos : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧ ∀ p ∈ t.uses, ∀ e : P.Eval p,
      ∀ {w f z}, (P₀).Fits w f → f.Thin U c z →
        e.tanGap (P.spec p) (B w) (J w f Y) (J w f Z) ≤ t.mult * f.mass *
          (e.tanGap (P.spec p) C (m.act C z Y) (m.act C z Z) + ε) := by
  obtain ⟨_,u,_,a,i⟩ := h.tone hy (half_pos pos)
  obtain ⟨_,vv,_,b,j⟩ := h.tone hz (half_pos pos)
  refine ⟨_, inter_mem u vv, _, lt_min a b, ?_⟩
  intro p hp e w f z fit tn
  have := h.good hp
  have q := i fit (tn.mono Set.inter_subset_left (min_le_left ..))
  have r := j fit (tn.mono Set.inter_subset_right (min_le_right ..))
  rw [dist_comm] at r
  refine (e.tanGap_triangle ..).trans ((add_le_add
    (((e.tanGap_le_tanDist ..).trans (e.tanDist_bound ..)).trans q)
    ((e.tanGap_triangle ..).trans (add_le_add le_rfl
      (((e.tanGap_le_tanDist ..).trans (e.tanDist_bound ..)).trans r)))).trans_eq ?_)
  rw [Port.D, e.tanGap_union, h.laws.packet.rank fit]
  rw [sub_sub_cancel]
  ring

/-- Detection: the tangent gap on a suitable translate sees the generic gap to within
a vanishing error. Use the full-period kernel splitting. -/
theorem detect [EvalRank] (hy : m.Core C Y) (hz : m.Core C Z) (pos : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ {u}, l.ValidAt p u → ∀ e : P.Eval p,
      ∃ z, gap Y Z - ε < e.tanGap (P.spec p) C (m.act C z Y) (m.act C z Z) := by
  have third : 0 < ε/3 := by positivity
  obtain ⟨_,u,c,hc,tone⟩ := h.tone_pair hy hz third
  filter_upwards [(tendsto_logPrime.const_mul_atTop hc).eventually (h.peak hy hz third)]
    with p low _ valid e
  by_contra! bad
  let w := c * logPrime p
  have lp := logPrime_pos p
  let f : Profile G := slab 0 (logPrime p) c
  have full : f.mass = w := by simp [f,w,mass_slab,hc.le,lp.le,mul_comm]
  have cap (x) : f x ≤ c := by
    by_contra! gt
    exact gt.not_ge ((le_slab hc.le).mp (le_refl f) x (hc.trans gt)).2
  have mul := h.setup.tape.mult_pos
  let Q (g : Profile G) :=
    e.tanGap (P.spec p) (B w) (J w g Y) (J w g Z) ≤
      t.mult * g.mass * (gap Y Z - ε + ε/3)
  suffices q : Q f by
    unfold Q at q
    rw [full] at q
    have k := le_of_mul_le_mul_left ((low f full p valid.mem e).trans q)
      (mul_pos mul (mul_pos hc lp))
    linarith only [k,pos]
  refine divide Q cap u ?_ ?_
  · intro a b le disj qa qb
    have mass := mass_sup_add_mass_inf a b
    rw [disj,mass_zero,add_zero] at mass
    refine (h.subadd valid e hc.le le_rfl le disj hy hz).trans
      ((add_le_add qa qb).trans_eq ?_)
    rw [mass,mul_add t.mult,add_mul]
  · intro g le z thin
    exact (tone p valid.mem e (slab_fits hc.le le_rfl le) thin).trans
      (mul_le_mul_of_nonneg_left (add_le_add (bad z) le_rfl)
        (mul_nonneg mul.le g.mass_nonneg))

end Rotor
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
