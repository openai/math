module

public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import OAI.NumberTheory.RankCircuits.EC.Regular
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Function field and its points

We use the meromorphic functions in the sense of the theta calculus
(`Theta.Ell`): quotients of two sections with the same automorphy
factors, up to generic equality. Orders are read in the complex local
coordinate on the uniformization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Filter Topology

namespace FF

abbrev GermC := Germ (cofinite (α := Pt)) ℂ

def sub (E : Geo) : Subring GermC where
  carrier := {f | ∃ s ∈ cofinite, ∃ u : Pt → ℂ, E.T.Ell s u ∧ f = (u : GermC)}
  zero_mem' := ⟨_, univ_mem, _, E.T.ell_const 0, rfl⟩
  one_mem' := ⟨_, univ_mem, _, E.T.ell_const 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨s,hs,_,hf,rfl⟩ ⟨t,ht,_,hg,rfl⟩
    exact ⟨_, inter_mem hs ht, _, (hf.restrict Set.inter_subset_left).add
      (hg.restrict Set.inter_subset_right), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨s,hs,_,hf,rfl⟩ ⟨t,ht,_,hg,rfl⟩
    exact ⟨_, inter_mem hs ht, _, (hf.restrict Set.inter_subset_left).mul
      (hg.restrict Set.inter_subset_right), rfl⟩
  neg_mem' := by
    rintro _ ⟨s,hs,_,hf,rfl⟩
    exact ⟨_, hs, _, hf.neg, rfl⟩

end FF

/-- Elliptic function field. -/
def FF (E : Geo) := ↥(FF.sub E)

namespace FF

variable {E : Geo}

instance : CommRing (FF E) := inferInstanceAs (CommRing ↥(FF.sub E))

def germ : FF E →+* GermC := (sub E).subtype

lemma germ_injective : Function.Injective (germ (E := E)) := Subtype.val_injective

variable {s : Set Pt} {u v : Pt → ℂ}

def ofEll (hs : s ∈ cofinite) (h : E.T.Ell s u) : FF E :=
  ⟨(u : GermC), _, hs, _, h, rfl⟩

lemma germ_ofEll (hs : s ∈ cofinite) (h : E.T.Ell s u) :
    germ (ofEll hs h) = (u : GermC) := rfl

lemma rep_exists (f : FF E) :
    ∃ s ∈ cofinite, ∃ u : Pt → ℂ, E.T.Ell s u ∧ germ f = (u : GermC) := f.property

def constant : ℂ →+* FF E where
  toFun c := ofEll univ_mem (E.T.ell_const c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra ℂ (FF E) := RingHom.toAlgebra constant

lemma germ_constant (c : ℂ) :
    germ (constant (E := E) c) = ((fun _ : Pt => c) : GermC) := rfl

instance : Nontrivial (FF E) := by
  refine nontrivial_of_ne 0 1 ?_
  intro h
  have := congrArg germ h
  change (((fun _ : Pt => (0 : ℂ))) : GermC) = ((fun _ : Pt => (1 : ℂ)) : GermC) at this
  obtain ⟨_,he⟩ := (Germ.coe_eq.mp this).exists
  exact zero_ne_one he


lemma up_generic : Tendsto Pt.up cofinite generic :=
  tendsto_comap_iff.mpr (by simpa +unfoldPartialApp [Function.comp_def, id] using
    (tendsto_id : Tendsto id cofinite (cofinite (α := Pt))))

lemma rep_ne (hs : s ∈ cofinite) (h : E.T.Ell s u) (hne : (u : GermC) ≠ 0) :
    ∀ᶠ P in cofinite, u P ≠ 0 := by
  obtain ⟨d,z,n,m,hn,-,he⟩ := h.sections
  have hn0 : n ≠ 0 := by
    rintro rfl
    apply hne
    apply Germ.coe_eq.mpr
    filter_upwards [hs] with P hP
    have : m P.up ≠ 0 ∧ 0 = u P * m P.up := by simpa using he P.up (by simpa)
    exact (mul_eq_zero.mp this.2.symm).resolve_right this.1
  filter_upwards [hs, up_generic.eventually (hn.generic_ne hn0)] with P hP hnP
  rw [(he P.up (by simpa)).2, pr_up] at hnP
  exact left_ne_zero_of_mul hnP

lemma eventually_ne {f : FF E} (hne : f ≠ 0) (h : germ f = (u : GermC)) :
    ∀ᶠ P in cofinite, u P ≠ 0 := by
  obtain ⟨s,hs,v,hv,hvf⟩ := f.rep_exists
  have : (v : GermC) ≠ 0 := by rw [← hvf, ← map_zero germ]; exact germ_injective.ne hne
  filter_upwards [rep_ne hs hv this, Germ.coe_eq.mp (h.symm.trans hvf)] with P hp he
  rwa [he]

lemma isField : IsField (FF E) where
  exists_pair_ne := ⟨0,1,zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro f hf
    obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
    refine ⟨ofEll (inter_mem hs (eventually_ne hf h)) ((E.T.ell_const 1).div
      (hu.restrict Set.inter_subset_left) (fun _ hp => hp.2)), germ_injective ?_⟩
    rw [map_mul, h, germ_ofEll]
    refine Germ.coe_eq (f := fun P => u P * (1 / u P)) (g := fun _ => 1) |>.mpr ?_
    filter_upwards [eventually_ne hf h] with P hp
    simp [hp]

instance : Field (FF E) := isField.toField

section Trace

variable {P : Pt} {f g : FF E}

def inc (E : Geo) (P : Pt) (t : ℂ) : Pt :=
  P + pr (E.T.chart.symm t)

@[simp] lemma inc_zero (E : Geo) (P : Pt) : inc E P 0 = P := by simp [inc]

lemma inc_generic (E : Geo) (P : Pt) : Tendsto (inc E P) (𝓝[≠] 0) cofinite := by
  have : Tendsto pr generic cofinite := tendsto_comap
  rw [show inc E P = pr ∘ fun t => P.up + E.T.chart.symm t from by funext; simp [inc]]
  exact this.comp ((E.T.tends_inc_ne _).mono_right (punctured_le_generic _))

lemma has_rep (f : FF E) : ∃ u : Pt → ℂ, germ f = (u : GermC) := by
  obtain ⟨_,_,_,_,h⟩ := f.rep_exists
  exact ⟨_,h⟩

def rep (f : FF E) : Pt → ℂ := f.has_rep.choose

lemma rep_spec (f : FF E) : germ f = (f.rep : GermC) := f.has_rep.choose_spec

/-- A representative in a punctured neighborhood. -/
def trace (f : FF E) (P : Pt) : ℂ → ℂ := f.rep ∘ inc E P

lemma trace_congr (h : germ f = (u : GermC)) (P) :
    f.trace P =ᶠ[𝓝[≠] 0] (fun t => u (inc E P t)) :=
  (inc_generic ..).eventually (Germ.coe_eq.mp (f.rep_spec.symm.trans h))

lemma trace_ratio (h : germ f = (u : GermC)) {n m : Z → ℂ}
    (hv : ∀ᶠ x in generic, u (pr x) = n x / m x)
    (d : ℤ) (z : Z) (x : Z) :
    f.trace (pr x) =ᶠ[𝓝[≠] 0] (fun t => E.T.trace d z n x t / E.T.trace d z m x t) := by
  apply (trace_congr h _).trans
  filter_upwards [((E.T.tends_inc_ne x).mono_right (punctured_le_generic _)).eventually hv] with t ht
  rw [inc, ← map_add, ht, Theta.trace, Theta.trace, div_div_div_cancel_right₀ (E.T.changeAt_ne _ _ _ _)]

lemma trace_ratio' (h : germ f = (u : GermC)) (hs : s ∈ cofinite) {n m : Z → ℂ}
    (hv : ∀ x, pr x ∈ s → m x ≠ 0 ∧ n x = u (pr x) * m x)
    (d : ℤ) (z : Z) (x : Z) :
    f.trace (pr x) =ᶠ[𝓝[≠] 0] (fun t => E.T.trace d z n x t / E.T.trace d z m x t) := by
  refine trace_ratio h ?_ d z x
  filter_upwards [show pr ⁻¹' s ∈ generic from preimage_mem_comap hs] with x hx
  exact (eq_div_iff (hv x hx).1).mpr (hv x hx).2.symm


lemma trace_mer (f : FF E) (P : Pt) : MeromorphicAt (f.trace P) 0 := by
  obtain ⟨s,hs,u,hu,h⟩ := f.rep_exists
  obtain ⟨d,z,n,m,hn,hm,hv⟩ := hu.sections
  rw [← pr_up P]
  exact (((hn.hol _).ana.meromorphicAt).div (hm.hol _).ana.meromorphicAt).congr
    (trace_ratio' h hs hv d z _).symm

lemma trace_ne (hf : f ≠ 0) (P : Pt) : ∀ᶠ t in 𝓝[≠] 0, f.trace P t ≠ 0 :=
  (inc_generic ..).eventually (eventually_ne hf f.rep_spec)

lemma trace_constant (P : Pt) (c : ℂ) :
    (constant (E := E) c).trace P =ᶠ[𝓝[≠] 0] (fun _ => c) :=
  trace_congr (germ_constant c) P

lemma trace_add (f g : FF E) (P : Pt) :
    (f+g).trace P =ᶠ[𝓝[≠] 0] f.trace P + g.trace P :=
  trace_congr (u := f.rep + g.rep) (by rw [map_add, f.rep_spec, g.rep_spec]; rfl) P

lemma trace_neg (f : FF E) (P : Pt) :
    (-f).trace P =ᶠ[𝓝[≠] 0] -f.trace P :=
  trace_congr (u := -f.rep) (by rw [map_neg, f.rep_spec]; rfl) P

lemma trace_mul (f g : FF E) (P : Pt) :
    (f*g).trace P =ᶠ[𝓝[≠] 0] f.trace P * g.trace P :=
  trace_congr (u := f.rep * g.rep) (by rw [map_mul, f.rep_spec, g.rep_spec]; rfl) P

end Trace

end FF
end OAI.NumberTheory.ShaFiniteness.Jets
