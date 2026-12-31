module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Bounds
import OAI.NumberTheory.Langlands.FRep.GlobalDescent
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Finite class functions for the symmetric moment estimates
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G]

def span := Submodule.span k {χ | ∃ X : FRep k G, X.Simple ∧ χ = X.char}

lemma regular [DecidableEq G] :
    ∃ X : FRep k G, ∀ g : G, X.char g = if g = 1 then Fintype.card G else 0 := by
  let ρ : Representation k G (G → k) := {
    toFun g := {
      toFun f x := f (x*g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    map_one' := LinearMap.ext fun f => funext fun x => congrArg f (mul_one x)
    map_mul' g h := LinearMap.ext fun f => funext fun x => congrArg f (mul_assoc x g h).symm }
  refine ⟨.of ρ, fun g => ?_⟩
  change LinearMap.trace _ _ (ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun k G), Matrix.trace]
  simp [ρ, Pi.single_apply]

section

variable [IsAlgClosed k]
  (c : G → k) (hc : ∀ a b, IsConj a b → c a = c b)
include hc

lemma conv_simple (X : FRep k G) (h : X.Simple) :
    (fun g => ∑ x, c x * X.char (g * x⁻¹)) ∈ span := by
  let f := ∑ x, c x • X.ρ x⁻¹
  have hf g : Commute f (X.ρ g) := by
    show f * X.ρ g = _
    symm
    simp only [f, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm, ← map_mul]
    apply Fintype.sum_equiv (MulAut.conj g).toEquiv
    intro x
    change c x • _ = c (g*x*g⁻¹) • X.ρ ((g*x*g⁻¹)⁻¹ * g)
    rw [hc x (g*x*g⁻¹) (isConj_iff.mpr ⟨g, rfl⟩)]
    simp [mul_assoc]
  obtain ⟨a,ha⟩ := h.exists_smul_of_commutes f hf
  have : (fun g => ∑ x, c x * X.char (g * x⁻¹)) = a • X.char := by
    funext g
    have he : LinearMap.trace k _ (X.ρ g * f) = a * LinearMap.trace k _ (X.ρ g) := by
      rw [ha, mul_smul_comm, show X.ρ g * LinearMap.id = X.ρ g from rfl, map_smul, smul_eq_mul]
    simpa [FRep.char, f, Finset.mul_sum] using he
  rw [this]
  exact span.smul_mem a (Submodule.subset_span ⟨X,h,rfl⟩)

lemma conv_mem (X : FRep k G) :
    (fun g => ∑ x, c x * X.char (g * x⁻¹)) ∈ span := by
  induction X using FRep.ses_induction with
  | zero X hd =>
    rw [(X.iso_zero_iff.mpr hd).char]
    simp
    exact span.zero_mem
  | step X Y Z e h ih =>
    rw [e.char]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact span.add_mem (conv_simple c hc X h) ih

lemma class_span [CharZero k] : c ∈ span := by
  classical
  obtain ⟨X,hX⟩ := regular (k := k) (G := G)
  apply (span.smul_mem_iff (show (Fintype.card G : k) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)).mp
  convert! conv_mem c hc X using 1
  funext g
  simp [hX, mul_inv_eq_one, mul_comm]

end

lemma sum_zero (X : FRep k G) (hs : X.Simple) (h : X.char ≠ 1) : ∑ g, X.char g = 0 := by
  let f := ∑ g, X.ρ g
  have hf g : X.ρ g * f = f := by
    simp only [f, Finset.mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) X.ρ
  suffices f = 0 by
    change (∑ g, LinearMap.trace k _ (X.ρ g)) = _
    rw [← map_sum]
    exact (congrArg (LinearMap.trace k _) this).trans (map_zero _)
  refine LinearMap.ext fun v => ?_
  let i : FRep.Hom 1 X :=
    ⟨LinearMap.toSpanSingleton k X (f v), fun g => LinearMap.ext fun a => by
      change (a : k) • f v = X.ρ g ((a : k) • f v)
      rw [map_smul, ← Module.End.mul_apply, hf]⟩
  have hi : i = 0 := by
    by_contra hn
    exact h ((FRep.simple_one.iso hs hn).char.symm.trans FRep.char_one)
  have : i (1 : k) = 0 := by rw [hi]; rfl
  change (1 : k) • f v = 0 at this
  exact (one_smul k (f v)).symm.trans this

public theorem finiteInputs [PeriodRings] [GeoAPI] : FiniteInputs where
  geometric := FRep.OpenKer.geometric
  span c h := class_span c h
  sum := sum_zero

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
