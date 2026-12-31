module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Launch
import OAI.NumberTheory.Langlands.FrobeniusLabel
import OAI.NumberTheory.Langlands.CompletelySplitBasic
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict

/-!
# Bring warm prime batches into a port

Each ground place in a warm window yields a whole bucket at level n,
with the desired coset, by fixing a place at level zero.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open FinPlace Real _root_.Finset _root_.Filter
open scoped Classical

variable {F K : Type} [Field F] [NumberField F]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {i : ClosureHom ℚ F} {R : Rows (AbsGal F) K}
  {H : OpenSubgroup (AbsGal F)} {k : ℕ}

namespace Lights

variable (t : Lights i R H k) {p : Pace} {n : ℕ}

@[expose] public noncomputable def ground (w : FinPlace (t.L n)) : FinPlace F :=
  w.restrict (LField.map (t.over n)).base

public theorem p_ground (w : FinPlace (t.L n)) : (t.ground w).p = w.p :=
  p_restrict ..

@[expose] public def Clean (p : Pace) : Prop :=
  ∀ a : Nat.Primes, p.T ≤ log a.val → (ratEquiv.symm a).Unram (t.L 0)

@[expose] public def Ticket (a : AbsGal F) (w : FinPlace (t.L n)) : Prop :=
  ∃ g, badge i (t.L n) g = w.arFrob ℚ ∧ g * a⁻¹ ∈ H

variable {a : AbsGal F}

public theorem clean {q : ℕ → Pace} (big : Tendsto (fun j => (q j).T) U.f atTop) :
    ∀ᶠ j in U.f, t.Clean (q j) := by
  obtain ⟨C,hC⟩ := ((eventually_cofinite.mp t.clear).image (fun a => log a.val)).bddAbove
  filter_upwards [big.eventually (eventually_gt_atTop C)] with j hj a ha
  by_contra hn
  exact (hC ⟨a, fun h => hn (h 0), rfl⟩).not_gt (hj.trans_le ha)

private theorem up (w : FinPlace (t.L n)) {u : FinPlace (t.L 0)}
    (hw : w.restrict (GField.incl (t.mono (Nat.zero_le _))) = u)
    (hu : u.ramIdx ℚ = 1) (ticket : t.Ticket a u) :
    t.ground w = t.ground u ∧ t.Ticket a w := by
  have le := t.mono (Nat.zero_le n)
  constructor
  · rw [ground,LField.map_le (t.over 0) (GField.toLField_le.mpr le)]
    rw [←hw]
    exact restrict_comp w _ _
  · have e : GField.res le (w.arFrob ℚ) = u.arFrob ℚ :=
      eq_arFrob_restrict _ (Subsingleton.elim ..) hw hu fun _ => (GField.incl_res ..).symm
    obtain ⟨g,hg,cos⟩ := ticket
    obtain ⟨f,hf⟩ := LField.exists_of_res_eq (t.over 0) le (e.trans hg.symm)
    refine ⟨f,hf,?_⟩
    rw [←hf,GField.res_proj] at e
    rw [show f*a⁻¹ = f*g⁻¹ * (g*a⁻¹) by group]
    exact H.mul_mem (t.fine 0 (e.trans hg.symm)).2.2 cos

private theorem bucket (c : t.Clean p) (b : Port p (t.L n))
    (v : FinPlace F) (hq : v.q = v.p.val)
    (rg : log v.q ∈ Set.Icc p.T (p.T+2))
    (hit : Hit H a v.aFrob) :
    ∃ s : Finset b.s,
      (∀ w ∈ s, Live p b.P w ∧ t.ground w.val = v ∧ t.Ticket a w.val) ∧
      log v.q / v.q / (t.L 0).d ≤ ∑ w ∈ s, mass b.P w := by
  have nr := c v.p (by rw [←hq]; exact rg.1)
  obtain ⟨x,hx⟩ := hit
  obtain ⟨u,eu,ef⟩ := (frobenius_label_iff (t.over 0) v nr
    (badge i (t.L 0) (x*v.aFrob*x⁻¹))).mpr ⟨x,rfl⟩
  rw [q_eq_p_iff_resDeg.mp hq,pow_one] at ef
  have tu : t.Ticket a u := ⟨_,ef.symm,hx⟩
  have pu : u.p = v.p := by rw [←eu,p_restrict]
  have nu : u.ramIdx ℚ = 1 := nr u (by rw [restrict_rat,pu])
  let f := GField.incl (t.mono (Nat.zero_le n))
  let s := u.over f
  have pr (w : s) : w.val.p.val = v.q := by
    rw [hq,←pu,←(mem_over ..).mp w.prop,p_restrict]
  choose z act eq using fun w : s => b.covers w.val (by rw [pr]; exact rg)
  have lp (w) : b.P.logP (z w) = log v.q := by rw [b.logP,eq,pr]
  refine ⟨s.attach.image z, ?_, ?_⟩
  · intro y hy
    obtain ⟨w,-,rfl⟩ := mem_image.mp hy
    refine ⟨⟨act w, (lp w).symm ▸ rg⟩, ?_⟩
    rw [eq,show v = t.ground u from eu.symm]
    exact t.up _ ((mem_over ..).mp w.prop) nu tu
  · have inj : Function.Injective z := by
      intro x y h; apply Subtype.ext; rw [←eq,←eq,h]
    have pos : (1:ℝ) ≤ v.q := by exact_mod_cast v.q_pos
    have hu : (1:ℝ) / (t.L 0).d ≤ u.toPlace.weight :=
      div_le_div_of_nonneg_right (by exact_mod_cast absDegree_pos u.toPlace.Comp)
        (by positivity)
    rw [sum_image inj.injOn, div_eq_mul_one_div (log _ / _)]
    refine (mul_le_mul_of_nonneg_left hu (div_nonneg (log_nonneg pos) (by positivity))).trans ?_
    rw [← sum_weight_over u f, mul_sum, ←sum_attach]
    apply sum_le_sum
    intro w _
    rw [mass,lp,b.n,eq,exp_neg,exp_log (by positivity),←div_eq_mul_inv]

public theorem fleet (c : t.Clean p) (b : Port p (t.L n))
    {P : FinPlace F → Prop} {sign : Bool}
    (h : Warm H a P p.T (exp (-p.η)) sign) :
    ∃ s : Finset b.s,
      (∀ w ∈ s, Live p b.P w ∧ (P (t.ground w.val) ↔ sign) ∧ t.Ticket a w.val) ∧
      exp (-p.η) / (t.L 0).d ≤ ∑ w ∈ s, mass b.P w := by
  obtain ⟨s,hs,hm⟩ := h
  choose batch good full using fun v : s => t.bucket c b v
    (hs v v.prop).1.1 (hs v v.prop).2.2 (hs v v.prop).1.2
  refine ⟨s.attach.biUnion batch,fun w hw => ?_, ?_⟩
  · obtain ⟨v,-,hv⟩ := mem_biUnion.mp hw
    obtain ⟨live,e,ticket⟩ := good v w hv
    exact ⟨live,by rw [e]; exact (hs v v.prop).2.1,ticket⟩
  · refine (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans ?_
    rw [sum_biUnion, sum_div, ←sum_attach]
    · exact sum_le_sum fun v _ => full v
    · intro v _ u _ ne
      exact disjoint_left.mpr fun _ hw hw' => ne (Subtype.ext
        ((good v _ hw).2.1.symm.trans (good u _ hw').2.1))

end Lights

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
