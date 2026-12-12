module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Ultralimit
import OAI.NumberTheory.Transcendence.Deep.Leading.Spot
import OAI.NumberTheory.Transcendence.Curves.Taylor.RationalGrowth
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality

/-!
# Extending a p-adic absolute value to all positive real values

The separation quotient of bounded sequences in the p-adic complex
numbers gives an algebraically closed analytic ultrapower. Its
absolute value attains every positive real value. Transfer the
thermal prices through this ultrapower and transport to the
complex field.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice UltrametricAbsoluteValue
open Filter Topology
open scoped Classical

namespace ValueGroup

lemma quotient_exists {R : Type} [CommRing R] (p : RingSeminorm R) :
    ∃ (S : Type) (_ : NormedCommRing S) (q : R →+* S), Function.Surjective q ∧
      ∀ x, ‖q x‖ = p x := by
  let : SeminormedCommRing R := { p.toSeminormedRing with mul_comm := mul_comm }
  exact ⟨SeparationQuotient R, inferInstance, SeparationQuotient.mkRingHom,
    SeparationQuotient.surjective_mk, fun _ => rfl⟩

variable (F : Type) [NormedField F] (u : Ultrafilter ℕ)

open scoped NNReal

def B : Subring (ℕ → F) where
  carrier := {x | ∃ r : ℝ≥0, ∀ᶠ n in u, ‖x n‖₊ ≤ r}
  zero_mem' := ⟨‖(0:F)‖₊, .of_forall fun _ => le_rfl⟩
  one_mem' := ⟨‖(1:F)‖₊, .of_forall fun _ => le_rfl⟩
  neg_mem' := by
    rintro x ⟨_,h⟩
    exact ⟨_,h.mono fun n hn => (nnnorm_neg (x n)).trans_le hn⟩
  add_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_add_le (x n) (y n)).trans (add_le_add e.1 e.2)⟩
  mul_mem' := by
    rintro x y ⟨_,h⟩ ⟨_,k⟩
    exact ⟨_,(h.and k).mono fun n e => (nnnorm_mul (x n) (y n)).trans_le (mul_le_mul' e.1 e.2)⟩

def const : F →+* B F u :=
  (Pi.constRingHom ℕ F).codRestrict (B F u) (fun x => ⟨‖x‖₊,.of_forall fun _ => le_rfl⟩)

variable {F u}

lemma mem_B {x : ℕ → F} {r} (h : Tendsto (fun n => ‖x n‖) u (𝓝 r)) : x ∈ B F u := by
  obtain ⟨b,hb⟩ := h.isBoundedUnder_le.eventually_le
  exact ⟨b.toNNReal,hb.mono fun n hn => show ‖x n‖ ≤ _ from hn.trans (Real.le_coe_toNNReal b)⟩

def value (x : B F u) : ℝ := limUnder u fun n => ‖x.val n‖

lemma limit (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 (value x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨r,h⟩ := x.property
  have h' : ∀ᶠ n in u, ‖x.val n‖ ∈ Set.Icc (0:ℝ) r := h.mono fun _ hn => ⟨norm_nonneg _,hn⟩
  obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map fun n => ‖x.val n‖)
    (le_principal_iff.mpr h')
  exact ⟨t,ht⟩

lemma value_mul (x y : B F u) : value (x*y) = value x * value y :=
  tendsto_nhds_unique_of_eventuallyEq (limit _) ((limit x).mul (limit y))
    (.of_forall fun n => norm_mul (x.val n) (y.val n))

variable (F u)
def semi : RingSeminorm (B F u) where
  toFun := value
  map_zero' := tendsto_nhds_unique_of_eventuallyEq (limit _) tendsto_const_nhds
    (.of_forall fun _ => norm_zero (E := F))
  add_le' x y := le_of_tendsto_of_tendsto' (limit _) ((limit x).add (limit y))
    fun n => norm_add_le (x.val n) (y.val n)
  neg' x := tendsto_nhds_unique_of_eventuallyEq (limit _) (limit x)
    (.of_forall fun n => norm_neg (x.val n))
  mul_le' x y := (value_mul x y).le

variable [IsUltrametricDist F]

lemma field_exists :
    ∃ (S : Type) (_ : Field S) (_ : UltrametricAbsoluteValue S) (q : B F u →+* S), Function.Surjective q ∧
      ∀ x : B F u, Tendsto (fun n => ‖x.val n‖) u (𝓝 (ν (q x))) := by
  obtain ⟨S,_,q,surj,h⟩ := quotient_exists (semi F u)
  change ∀ x, ‖q x‖ = value x at h
  have l (x : B F u) : Tendsto (fun n => ‖x.val n‖) u (𝓝 ‖q x‖) := h x ▸ limit x
  have one : ‖(1:S)‖ = 1 := by
    rw [← map_one q]
    exact tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
      (.of_forall fun _ => (norm_one : ‖(1:F)‖ = 1))
  have field : IsField S := by
    refine ⟨⟨1,0,fun e => by simp [e] at one⟩,mul_comm,?_⟩
    intro a ha
    obtain ⟨x,rfl⟩ := surj a
    have p := norm_pos_iff.mpr ha
    let y : B F u := ⟨fun n => (x.val n)⁻¹,
      mem_B (by simpa using (l x).inv₀ p.ne')⟩
    refine ⟨q y, ?_⟩
    rw [← map_mul, ← map_one q, ← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    apply tendsto_nhds_unique_of_eventuallyEq (l _) tendsto_const_nhds
    filter_upwards [(l x).eventually (lt_mem_nhds p)] with n hn
    change ‖x.val n * (x.val n)⁻¹ - 1‖ = 0
    rw [mul_inv_cancel₀ (norm_pos_iff.mp hn),sub_self,norm_zero]
  let w : AbsoluteValue S ℝ := {
    toFun := norm
    nonneg' := norm_nonneg
    eq_zero' := fun _ => norm_eq_zero
    add_le' := norm_add_le
    map_mul' := by
      intro a b
      obtain ⟨x,rfl⟩ := surj a
      obtain ⟨y,rfl⟩ := surj b
      rw [← map_mul,h,h,h,value_mul] }
  have ultra : IsNonarchimedean w := by
    intro a b
    obtain ⟨x,rfl⟩ := surj a
    obtain ⟨y,rfl⟩ := surj b
    rw [← map_add]
    exact le_of_tendsto_of_tendsto' (l _) ((l x).max (l y))
      fun n => IsUltrametricDist.norm_add_le_max (x.val n) (y.val n)
  let := field.toField
  exact ⟨S,inferInstance,⟨w,ultra⟩,q,surj,l⟩

variable {F u}

open Polynomial in
omit [IsUltrametricDist F] in
lemma algClosed [IsAlgClosed F] {S : Type} [Field S] (q : B F u →+* S)
    (h : Function.Surjective q) : IsAlgClosed S := by
  apply IsAlgClosed.of_exists_root
  intro g mg ig
  obtain ⟨p,rfl,d,m⟩ := lifts_and_degree_eq_and_monic (Polynomial.map_surjective q h g) mg
  let π (n : ℕ) : B F u →+* F := (Pi.evalRingHom _ n).comp (B F u).subtype
  choose x hx using fun n => IsAlgClosed.exists_root (p.map (π n))
    (by rw [m.degree_map,d]; exact ig.degree_pos.ne')
  have b : x ∈ B F u := by
    choose r hr using fun i => (p.coeff i).property
    let s := Finset.range p.natDegree
    refine ⟨s.sup r + 1, ?_⟩
    filter_upwards [(eventually_all_finset s).mpr fun i _ => hr i] with n hn
    refine ((hx n).norm_lt_cauchyBound (m.map _).ne_zero).le.trans ?_
    rw [cauchyBound,m.natDegree_map,(m.map _).leadingCoeff,nnnorm_one,div_one]
    refine add_le_add (Finset.sup_le fun i hi => ?_) le_rfl
    rw [coeff_map]
    exact (hn i hi).trans (Finset.le_sup (f := r) hi)
  let y : B F u := ⟨x,b⟩
  have e : p.eval y = 0 := by
    ext n
    change π n _ = 0
    rw [← eval_map_apply]
    exact hx n
  exact ⟨q y, by rw [eval_map_apply,e,map_zero]⟩

open Cardinal in
lemma to_complex [IsAlgClosed F] [CharZero F] (hF : #F = 𝔠) (u : Ultrafilter ℕ) :
    ∃ (_ : UltrametricAbsoluteValue ℂ) (q : B F u →+* ℂ), Function.Surjective q ∧
      ∀ x : B F u, Tendsto (fun n => ‖x.val n‖) u (𝓝 (ν (q x))) := by
  obtain ⟨S,_,_,q,h,g⟩ := field_exists F u
  let i := q.comp (const F u)
  have : IsAlgClosed S := algClosed q h
  have : CharZero S := charZero_of_injective_ringHom i.injective
  have card : #S = 𝔠 := by
    refine le_antisymm ((mk_le_of_surjective h).trans ((mk_subtype_le _).trans ?_))
      (hF ▸ mk_le_of_injective i.injective)
    simp [hF]
  obtain ⟨e⟩ : Nonempty (S ≃+* ℂ) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [card]; exact aleph0_lt_continuum) (Cardinal.eq.mp (by rw [card,mk_complex]))
  let : UltrametricAbsoluteValue ℂ := {
    ν := ν.comp (f := e.symm.toRingHom) e.symm.injective
    ultrametric := by
      intro a b
      change ν (e.symm (a+b)) ≤ _
      rw [map_add]
      exact UltrametricAbsoluteValue.ultrametric .. }
  refine ⟨inferInstance,e.toRingHom.comp q, e.surjective.comp h, fun x => ?_⟩
  change Tendsto _ _ (𝓝 (ν (e.symm (e (q x)))))
  rw [e.symm_apply_apply]
  exact g x

lemma lift : NonarchimedeanPriceExtension := by
  intro p hp
  let u : Ultrafilter ℕ := .of atTop
  obtain ⟨v,q,h,g⟩ := to_complex (Deep.Leading.cp_card p) u
  have radius (t : ℝ) : ∃ z : ℂ, ν z = Real.exp t := by
    have c : Real.exp t ∈ closure (Set.range (norm : ℂ_[p] → ℝ)) :=
      mem_closure_iff_frequently.mpr
        ((Curves.DiskEstimates.frequently_norm ℂ_[p] (Real.exp_pos t)).mono fun _ ht => ht.2.2)
    obtain ⟨a,ha,la⟩ := mem_closure_iff_seq_limit.mp c
    choose x e using ha
    have hx : Tendsto (fun n => ‖x n‖) atTop (𝓝 (Real.exp t)) := by simp only [e]; exact la
    have l := hx.mono_left (Ultrafilter.of_le atTop)
    exact ⟨_,tendsto_nhds_unique (g ⟨x,mem_B l⟩) l⟩
  let m : UltralimitPriceModel ℂ (fun _ => ℂ_[p]) u := {
    R a x := ∃ y : B ℂ_[p] u, q y = a ∧ y.val = x
    total a := (h a).elim fun y e => ⟨_,y,e,rfl⟩
    zero := ⟨_,map_zero q,rfl⟩
    one := ⟨_,map_one q,rfl⟩
    neg := by rintro _ _ ⟨y,rfl,rfl⟩; exact ⟨_,map_neg q y,rfl⟩
    add := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_add q y z,rfl⟩
    mul := by rintro _ _ _ _ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩; exact ⟨_,map_mul q y z,rfl⟩
    norm := by rintro _ _ ⟨y,rfl,rfl⟩; exact g y }
  let i := q.comp (const ℂ_[p] u)
  let c : LocalPriceExtension p := {
    ι := i
    norm z := tendsto_nhds_unique (g (const ℂ_[p] u z)) tendsto_const_nhds
    up P := m.price fun _ => P
    eq P _ _ _ L x := by
      have r : m.Vec (i ∘ x) (fun _ => x) := fun j => ⟨const ℂ_[p] u (x j),rfl,rfl⟩
      exact tendsto_nhds_unique (m.price_lim (fun _ => P) L r) tendsto_const_nhds
    congr P Q _ _ _ L M e := by
      funext x
      exact tendsto_nhds_unique_of_eventuallyEq
        (m.price_lim (fun _ => P) L (m.cast_vec x))
        (m.price_lim (fun _ => Q) M (m.cast_vec x)) (.of_forall fun _ => congrFun e _) }
  exact ⟨{ toUltrametricAbsoluteValue := v, surj := radius },⟨c⟩⟩

end ValueGroup

public theorem NonarchimedeanPriceExtension.holds : NonarchimedeanPriceExtension := ValueGroup.lift

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
