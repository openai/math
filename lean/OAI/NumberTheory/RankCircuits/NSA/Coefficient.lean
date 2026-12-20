module
public import OAI.NumberTheory.RankCircuits.NSA.Scale
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter

open Growth Polynomial IntermediateField

/-!
# Residue coefficient field

Represent the residue field at a scale *inside* the hyperreals,
by a maximal moderate subfield. We prove this directly, using
intermediate value in the hyperreals to lift simple roots.
-/

namespace Scale

def IsModField (G : Scale) (K : Subfield ℝˢ) : Prop := ∀ x ∈ K, G.Mod x

opaque coefficientChoice (G : Scale) : {K : Subfield ℝˢ //
    (stdRingHom ℝ).fieldRange ≤ K ∧ Maximal G.IsModField K} := by
  apply Classical.indefiniteDescription
  refine zorn_le_nonempty₀ {K | G.IsModField K} ?_ _ ?_
  · intro c h hc K hK
    have : Nonempty c := ⟨⟨K,hK⟩⟩
    refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (ι:=c) Subtype.val ⟨x,hx⟩⟩
    intro x hx
    obtain ⟨L,hL⟩ := (Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
    exact h L.2 x hL
  · rintro _ ⟨x,rfl⟩
    exact mod_std _ x

def coefficient (G : Scale) : Subfield ℝˢ := G.coefficientChoice.val

theorem std_mem (G : Scale) (x : ℝ) : std x ∈ G.coefficient :=
  G.coefficientChoice.property.1 ⟨x,rfl⟩

variable {G : Scale} {x y : ℝˢ}

theorem mod_mem (h : x ∈ G.coefficient) : G.Mod x :=
  G.coefficientChoice.property.2.1 x h

theorem nontiny_mem (h : x ∈ G.coefficient) (hx : x ≠ 0) : ¬ G.Tiny x := by
  have := mod_mem (G.coefficient.inv_mem h)
  trop

local notation "K" => G.coefficient

private theorem mod_eval (hx : G.Mod x) (p : Polynomial K) : G.Mod (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact mod_mem a.property
  | add p q h g => rw [map_add]; exact h.add g
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact h.mul hx

/-- Maximality: a denominator almost vanishes. -/
private theorem denominator (hx : G.Mod x) (hn : x ∉ K) :
    ∃ p : Polynomial K, aeval x p ≠ 0 ∧ G.Tiny (aeval x p) := by
  let L := IntermediateField.adjoin K {x}
  have : ¬ G.IsModField L.toSubfield := by
    intro h
    have hl : K ≤ L.toSubfield :=
      fun z hz => L.algebraMap_mem ⟨z,hz⟩
    have hl' := G.coefficientChoice.property.2.2 h hl
    exact hn (hl' (mem_adjoin_simple_self K x))
  unfold IsModField at this
  push Not at this
  obtain ⟨z,hz,h⟩ := this
  obtain ⟨r,s,rfl⟩ := (mem_adjoin_simple_iff K _).mp hz
  have hr := mod_eval hx r
  refine ⟨s,?_⟩
  trop only [h,hr]

private theorem shift (hx : G.Mod x) {d : ℝˢ} (hd : G.Mod d) (p : Polynomial K) :
    ∃ m, G.Mod m ∧ aeval (x+d) p =
      aeval x p + d * (aeval x (derivative p) + d*m) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0, G.mod_zero, by simp⟩
  | add p q h g =>
    obtain ⟨m,hm,e⟩ := h
    obtain ⟨n,hn,f⟩ := g
    refine ⟨m+n,hm.add hn,?_⟩
    simp only [map_add,e,f]
    ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨m,hm,e⟩ := h
    refine ⟨aeval x (derivative p) + (x+d)*m, (mod_eval hx _).add ((hx.add hd).mul hm),?_⟩
    rw [derivative_mul, derivative_X, mul_one]
    simp only [map_add, map_mul, aeval_X,e]
    ring

private theorem eval_internal (p : Polynomial K) :
    ∃ f : ℝˢ ⟶ᵢ ℝˢ, (★(Continuous f) : Prop) ∧ ∀ x, aeval x p = f x := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    standardize
    exact ⟨fun _ => _,continuous_const, fun _ => rfl⟩
  | add p q h g =>
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨k,hk,s⟩ := g
    simp only [map_add,e,s]
    standardize with hf hk
    exact ⟨_, hf.add hk, fun _ => rfl⟩
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc]
    generalize C a * X^n = p at *
    obtain ⟨f,hf,e⟩ := h
    simp only [map_mul,aeval_X,e]
    standardize with hf
    exact ⟨_,hf.mul continuous_id',fun _ => rfl⟩

private theorem iv (p : Polynomial K) :
    (min (aeval x p) (aeval y p) ≤ 0 ∧ 0 ≤ max (aeval x p) (aeval y p)) →
    ∃ z, (min x y ≤ z ∧ z ≤ max x y) ∧ aeval z p = 0 := by
  obtain ⟨f,h,e⟩ := eval_internal p
  simp only [e]
  standardize with h
  exact fun hx => intermediate_value_uIcc h.continuousOn hx

private theorem newton (hx : G.Mod x) (p : Polynomial K)
    (hp : G.Tiny (aeval x p)) (hder : ¬ G.Tiny (aeval x (derivative p))) :
    ∃ z, x =ₐ[G.v] z ∧ aeval z p = 0 := by
  let d := - (2 * aeval x p) / aeval x (derivative p)
  have hd : G.Tiny d := by unfold d; trop
  obtain ⟨m,hm,e⟩ := shift hx hd.mod p
  have hd' : d * aeval x (derivative p) = -(2 * aeval x p) :=
    div_mul_cancel₀ _ (by trop)
  rw [mul_add, hd'] at e
  obtain ⟨z,hz,h⟩ := iv (x:=x) (y:=x+d) p (by trop)
  exact ⟨z, by trop only [hz,hd], h⟩

private theorem lift_induct (n : ℕ) :
    ∀ x, G.Mod x → ∀ p : Polynomial K, p.natDegree = n → p ≠ 0 → G.Tiny (aeval x p) →
      ∃ z ∈ K, x =ₐ[G.v] z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx p pn pne pe
    have pd : p.natDegree ≠ 0 := by
      intro h0
      have eq := eq_C_of_natDegree_eq_zero h0
      rw [eq, aeval_C] at pe
      have hc : (p.coeff 0 : ℝˢ) ≠ 0 := by
        intro h
        have : p.coeff 0 = 0 := Subtype.ext h
        exact pne (eq.trans (by rw [this,map_zero]))
      exact nontiny_mem (p.coeff 0).property hc pe
    subst n
    by_cases hd : G.Tiny (aeval x (derivative p))
    · exact ih _ (natDegree_derivative_lt pd) _ hx _ rfl (derivative_ne_zero.mpr pd) hd
    obtain ⟨z,e,hz⟩ := newton hx p pe hd
    by_cases h : z ∈ K
    · exact ⟨z,h,e⟩
    have zm : G.Mod z := by trop only [hx,e]
    obtain ⟨q,qn,qt⟩ := denominator zm h
    have ev : aeval z q = aeval z (q%p) := by
      calc
        _ = aeval z (q%p + p * (q/p)) := by rw [EuclideanDomain.mod_add_div]
        _ = _ := by rw [map_add,map_mul,hz,zero_mul,add_zero]
    rw [ev] at qn qt
    have pn : q%p ≠ 0 := fun h => qn (by rw [h,map_zero])
    obtain ⟨w,hw,ew⟩ := ih _ (natDegree_mod_lt q pd) _ zm _ rfl pn qt
    exact ⟨w,hw,e.trans ew⟩

theorem coefficient_surj (hx : G.Mod x) : ∃ z ∈ K, x =ₐ[G.v] z := by
  by_cases h : x ∈ K
  · exact ⟨x,h,.refl _⟩
  obtain ⟨p,n,t⟩ := denominator hx h
  exact lift_induct _ x hx p rfl (fun h => n (by rw [h,map_zero])) t

end Scale
end OAI.NumberTheory.RankCircuits.NSA
