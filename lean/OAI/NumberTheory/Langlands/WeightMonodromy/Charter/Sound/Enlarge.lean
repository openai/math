module
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound.DdR
public import OAI.NumberTheory.Langlands.Period.Factor.Statement
import OAI.NumberTheory.Langlands.Period.Factor.Operators

/-!
# Translation lemmas for semistable periods
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

set_option autoImplicit false

open scoped TensorProduct
open Function

attribute [local instance] scalars tower

variable {p : ℕ} [Fact p.Prime]
variable [PeriodRings]

open Period

section

variable {K : Type} [NontriviallyNormedField K]
variable (b : Flask p) (X Y : GaloisRep p K)

/-- Map from the narrower-ring periods into ordinary tensors. -/
public def into : Factor.Space X →ₗ[QpBar p] T X b.fill.S :=
  (pass X b.S).toLinearMap ∘ₗ PT.map LinearMap.id b.compare.toLinearMap

lemma into_intertwine (a : Module.End ℚ_[p] (BSt p)) (a' : Module.End ℚ_[p] b.S)
    (ha : ∀ x, a' (b.compare x) = b.compare (a x)) (f : X →ₗ[QpBar p] Y) (x) :
    tensor X Y f a' (into b X x) = into b Y (PT.map f a x) := by
  have e : a' ∘ₗ b.compare.toLinearMap = b.compare.toLinearMap ∘ₗ a :=
    LinearMap.ext ha
  simp only [into, LinearMap.comp_apply, LinearEquiv.coe_coe, tensor_pass, PT.map_map, e,
    LinearMap.id_comp, LinearMap.comp_id]

public theorem into_natural (f : X →ₗ[QpBar p] Y) (x) :
    tensor X Y f LinearMap.id (into b X x) =
      into b Y (PT.map f LinearMap.id x) :=
  into_intertwine _ _ _ _ _ (fun _ => rfl) _ _

variable {b}

public theorem into_N (hb : b.Adequate) (x) :
    tensor X X LinearMap.id b.fill.N (into b X x) = into b X (Factor.N X x) :=
  into_intertwine _ _ _ _ _ hb.mon _ _

lemma into_φ (hb : b.Adequate) (x) :
    tensor X X LinearMap.id b.fill.φ.toLinearMap (into b X x) =
      into b X (Factor.F X x) :=
  into_intertwine _ _ _ (BSt.phi p).toLinearMap _ hb.phi _ _

variable [PeriodRingFacts]

public theorem into_injective (hb : b.Adequate) : Injective (into b X) := by
  refine (pass X b.S).injective.comp (PT.map_injective injective_id fun x y e => ?_)
  exact BSt.injective p ((hb.inc x).symm.trans ((congrArg b.inc e).trans (hb.inc y)))

end

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v}
variable [LocalFld s.K] (h : (resChar s.K).val = p) (q : resCard s.K = v.q)
variable {b : Flask p} (hb : b.Adequate)
variable (X : GaloisRep p s.K) (H : OpenSubgroup (AbsGal s.K))

include hb

public theorem into_descent (g) (x) :
    descent b.fill (lift h q) X g (into b X x) =
      into b X (Factor.descent h X g x) :=
  into_intertwine _ _ _ _ _ (hb.act _) _ _

lemma into_mem {x} (hx : x ∈ Factor.D h X H) :
    into b X x ∈ D b.fill (lift h q) X H := by
  rw [D, Submodule.mem_iInf]
  intro g
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, into_descent h q hb]
  exact congrArg (into b X) (hx g)

lemma onto {x} (hx : x ∈ D b.fill (lift h q) X H) :
    ∃ y ∈ Factor.D h X H, into b X y = x := by
  obtain ⟨x, rfl⟩ := (pass X b.fill.S).surjective x
  have d : ∀ g : H,
      PT.map (X.ρ g) (b.act (Factor.gal h H g)).toLinearMap x = x := by
    simp only [D, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero, descent, tensor_pass] at hx
    exact fun g => (pass X b.fill.S).injective (hx g)
  obtain ⟨y, hy, e⟩ := hb.period (FRep.comp X H.toSubgroup.subtype) (Factor.gal h H)
    (Factor.open_range h H) x d
  exact ⟨y, hy, congrArg (pass X b.fill.S) e⟩

variable [PeriodRingFacts]

/-- Same periods. -/
public def expand : Factor.D h X H ≃ₗ[QpBar p] D b.fill (lift h q) X H :=
  LinearEquiv.ofBijective ((into b X).restrict (fun _ => into_mem h q hb X H)) (by
    refine ⟨fun x y e => Subtype.ext (into_injective X hb (congrArg Subtype.val e)), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, rfl⟩ := onto h q hb X H hx
    exact ⟨⟨y, hy⟩, rfl⟩)

public theorem expand_val (x) : (expand h q hb X H x).val = into b X x := by
  rw [expand]
  exact Eq.refl (into b X x)

public theorem semistable_iff :
    Semistable b.fill (lift h q) X H ↔ Factor.Expected h X H := by
  rw [Semistable, ← (expand h q hb X H).finrank_eq]
  rfl

omit hb [PeriodRings] [PeriodRingFacts] in
public lemma semiPow {k M N : Type} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M → N) (g : M ≃ₗ[k] M) (i : N ≃ₗ[k] N)
    (e : Semiconj f g i) (n : ℤ) :
    Semiconj f ⇑(g ^ n) ⇑(i ^ n) := by
  intro x
  induction n using Factor.step with
  | zero => simp
  | eq => rw [zpow_add, zpow_add, zpow_one, zpow_one, LinearEquiv.mul_apply, e,
      LinearEquiv.mul_apply, i.injective.eq_iff]

/-- Bijective Frobenius transported through comparison. -/
public def phiD : D b.fill (lift h q) X H ≃ₗ[QpBar p] D b.fill (lift h q) X H :=
  (expand h q hb X H).symm ≪≫ₗ
  restrict (Factor.F X) (Factor.F_mem h X H) ≪≫ₗ
  expand h q hb X H

lemma phi_pow_val (n : ℤ) (x) :
    ((expand h q hb X H).symm ((phiD h q hb X H ^ n) x)).val =
    (Factor.F X ^ n) ((expand h q hb X H).symm x).val := by
  refine semiPow (fun y => ((expand h q hb X H).symm y).val)
    (phiD h q hb X H) (Factor.F X) (fun y => ?_) n x
  simp only [phiD, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

public lemma phi_expand (n : ℤ) (x) :
    ((phiD h q hb X H ^ n) (expand h q hb X H x)).val = into b X ((Factor.F X ^ n) x) := by
  conv => lhs; arg 1; rw [← (expand h q hb X H).apply_symm_apply
    ((phiD h q hb X H ^ n) _)]
  rw [expand_val, phi_pow_val, LinearEquiv.symm_apply_apply]

public lemma phiD_val (x) :
    (phiD h q hb X H x).val = tensor X X LinearMap.id b.fill.φ.toLinearMap x := by
  obtain ⟨x, rfl⟩ := (expand h q hb X H).surjective x
  rw [expand_val, into_φ X hb]
  simpa only [zpow_one] using phi_expand h q hb X H 1 x

variable (b) in
public def base : L₀ (lift h q) H →ₐ[ℚ_[p]] b.fill.S :=
  b.compare.comp (BSt.base (Factor.gal h H))

public lemma inc_base (a) : b.fill.inc (base h q b H a) = b.fill.const a :=
  (hb.inc _).trans (BSt.map_base (i := Factor.gal h H) a)

public lemma expand_fiber (τ : L₀ (lift h q) H →ₐ[ℚ_[p]] QpBar p) (x : Factor.D h X H) :
    (∀ a, times X (base h q b H a) (expand h q hb X H x).val =
      τ a • (expand h q hb X H x).val) ↔ x.val ∈ Factor.fiber h X H τ := by
  erw [Factor.fiber, Submodule.mem_inf, and_iff_right x.property]
  change _ ↔ ∀ a, _
  refine forall_congr' fun a => ?_
  let m := BSt.base (Factor.gal h H) a
  rw [expand_val, times, into_intertwine _ _ _ (LinearMap.mul ℚ_[p] _ m)
    _ (fun _ => (map_mul b.compare m _).symm), ← map_smul, (into_injective X hb).eq_iff]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
