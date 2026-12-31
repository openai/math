module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Band
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.RightStab

/-!
# Candidate filtration
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

namespace Problem
variable (p : Problem W V)

/-- Largest subgroup over classical level r stabilizing the shallower bands. -/
def step (r : ℝ) : Subgroup W :=
  (ram r).comap p.π.toMonoidHom ⊓ ⨅ (a : ℝ) (b : ℝ) (_ : 0 ≤ a) (_ : a < b) (_ : b ≤ r),
    rightStab (p.stripe a b)

variable {a b r s : ℝ} {x : W}

lemma mem_step : x ∈ p.step r ↔ p.π x ∈ ram r ∧
    ∀ a b, 0 ≤ a → a < b → b ≤ r → x ∈ rightStab (p.stripe a b) := by
  simp [step]

lemma normal_step (r : ℝ) : (p.step r).Normal where
  conj_mem x hx y := by
    rw [mem_step] at hx ⊢
    constructor
    · rw [map_mul,map_mul,map_inv]
      exact Subgroup.Normal.conj_mem inferInstance _ hx.1 _
    intro a b ha hab hb
    exact (normal_rightStab _ (p.stripe_conj a b)).conj_mem x (hx.2 _ _ ha hab hb) y

lemma closed_step (r : ℝ) : IsClosed (p.step r : Set W) := by
  simp only [step, Subgroup.coe_inf, Subgroup.coe_iInf]
  apply IsClosed.inter ((UpperRam.closed r).preimage (map_continuous p.π))
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun ha =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  have := p.stripe_finite ha b
  exact isClosed_rightStab _

lemma step_inertia_iff : p.π x ∈ inertia V ↔ x ∈ inertia W := by
  rw [mem_inertia,mem_inertia,p.law.degree]

lemma step_le (r : ℝ) : p.step r ≤ inertia W :=
  fun _ hx => p.step_inertia_iff.mp (ram_le _ _ (p.mem_step.mp hx).1)

lemma step_nonpos (hr : r ≤ 0) : p.step r = inertia W := by
  refine le_antisymm (p.step_le r) fun x hx => p.mem_step.mpr ⟨?_,?_⟩
  · rw [ram_of_nonpos _ hr,p.step_inertia_iff]
    exact hx
  intro a b ha hab hb
  exact (hab.not_ge ((hb.trans hr).trans ha)).elim

lemma compact_step (r : ℝ) : IsCompact (p.step r : Set W) :=
  (show IsCompact (inertia W : Set W) from compact_ker).of_isClosed_subset
    (p.closed_step r) (p.step_le r)

lemma anti_step : Antitone p.step := by
  intro a b hab x hx
  rw [mem_step] at hx ⊢
  exact ⟨UpperRam.antitone hab hx.1, fun c d hc hcd hd =>
    hx.2 _ _ hc hcd (hd.trans hab)⟩

lemma stripe_right (ha : 0 ≤ a) (hab : a < b) (hx : x ∈ p.step b) :
    (p.stripe a b).map (· * x) = p.stripe a b :=
  (mem_rightStab _ _).mp ((p.mem_step.mp hx).2 _ _ ha hab le_rfl)

lemma left_step (r : ℝ) : p.step r = ⨅ s < r, p.step s := by
  refine le_antisymm (le_iInf₂ fun s hs => p.anti_step hs.le) ?_
  intro x hx
  simp only [Subgroup.mem_iInf] at hx
  rw [mem_step]
  constructor
  · rw [p.rich.left r]
    simp only [Subgroup.mem_iInf]
    exact fun s hs => (p.mem_step.mp (hx s hs)).1
  intro a b ha hab hb
  rw [mem_rightStab]
  ext S hS
  rw [Measure.map_apply (by fun_prop) hS,p.stripe_lim ha hab,p.stripe_lim ha hab S]
  refine iSup_congr fun c => iSup_congr fun hc => ?_
  rcases hc.1.eq_or_lt with rfl | hac
  · have (T : Set W) : p.stripe a a T = 0 := by simpa using p.stripe_bound ha a T
    rw [this,this]
  rw [← Measure.map_apply (by fun_prop) hS,p.stripe_right ha hac (hx c (hc.2.trans_le hb))]

lemma ae_stripe_inertia (a b : ℝ) :
    ∀ᵐ x ∂p.stripe a b, x ∈ inertia W :=
  (p.ae_stripe a b).mono fun _ hx => p.step_inertia_iff.mp (deep_le hx.1)

/-- Since mass in longer bands is concentrating at 1 by finiteness
elsewhere, no nonidentity element can stabilize all bands. -/
lemma bot_step : (⨅ r, p.step r) = ⊥ := by
  apply bot_unique
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  rw [Subgroup.mem_bot]
  by_contra h
  obtain ⟨U,S,hU,hS,h1,hxS,hd⟩ := t2_separation (Ne.symm h)
  let I := (inertia W : Set W)
  have hI : IsCompact I := compact_ker
  let A := I \ U
  let B := I \ (· * x) ⁻¹' S
  have ha := p.law.finite.lt_top (s := A) (hI.diff hU) (fun h => h.2 h1)
  have hb := p.law.finite.lt_top (s := B) (hI.diff (hS.preimage (by fun_prop)))
    (fun h => h.2 (by simpa))
  have he := ENNReal.add_lt_top.mpr ⟨ha,hb⟩
  obtain ⟨t,ht,hfin⟩ := exists_between he
  let r := t.toReal
  have hr : 0 < r := ENNReal.toReal_pos (ne_of_gt (bot_le.trans_lt ht)) hfin.ne
  have hr' : p.stripe 0 r univ = t := by
    rw [p.stripe_mass le_rfl,sub_zero,ENNReal.ofReal_toReal hfin.ne]

  apply ht.not_ge
  rw [← hr', ← compl_union_self U]
  refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
  · refine le_trans (measure_mono_ae ?_) (p.stripe_le 0 r A)
    exact (p.ae_stripe_inertia 0 r).mono fun _ h h' => ⟨h,h'⟩
  rw [← p.stripe_right le_rfl hr (hx r), Measure.map_apply (by fun_prop) hU.measurableSet]
  refine le_trans (measure_mono_ae ?_) (p.stripe_le 0 r B)
  exact (p.ae_stripe_inertia 0 r).mono fun _ h h' => ⟨h,fun h'' => disjoint_left.mp hd h' h''⟩

@[instance_reducible] def upper : UpperRam W where
  ram := p.step
  normal := p.normal_step
  closed := p.closed_step
  antitone := p.anti_step
  ram_of_nonpos _ := p.step_nonpos
  iInf_eq_bot := p.bot_step

end Problem

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
