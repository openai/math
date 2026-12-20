module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness

/-- One choice of algebraic closure (with a type wrapper for instance convenience). -/
@[no_expose] def Qbar : Type := AlgebraicClosure ℚ

@[no_expose] instance : Field Qbar := (inferInstance : Field (AlgebraicClosure ℚ))
instance : CharZero Qbar := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosure ℚ Qbar := by
  convert! AlgebraicClosure.instIsAlgClosure ℚ
instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ

namespace Galois

open scoped Classical Topology
open WeierstrassCurve.Affine Filter

section Cohomology

variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
  (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω]

/-- Coefficients: all geometric points, including the point at infinity. -/
abbrev Points := (E.toAffine.baseChange Ω).Point

variable {K Ω} in
def act (σ : Gal(Ω/K)) : Points E Ω →+ Points E Ω :=
  Point.map σ.toAlgHom

lemma act_one (P : Points E Ω) : act E (1 : Gal(Ω/K)) P = P := by cases P <;> rfl

lemma act_mul (σ τ : Gal(Ω/K)) (P : Points E Ω) :
    act E (σ * τ) P = act E σ (act E τ P) := by cases P <;> rfl

variable [IsAlgClosure K Ω]

-- Elementary helper included to keep the statement over Mathlib only.
open IntermediateField in
omit [CharZero K] [CharZero Ω] in
lemma fixes_eventually (x : Ω) : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, σ x = x := by
  refine (krullTopology_mem_nhds_one_iff ..).2
    ⟨adjoin K {x}, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x), ?_⟩
  exact fun _ h => (IntermediateField.mem_fixingSubgroup_iff ..).mp h x (mem_adjoin_simple_self K x)

lemma continuous_action (P : Points E Ω) : IsLocallyConstant (fun σ : Gal(Ω/K) => act E σ P) := by
  have h : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, act E σ P = P := by
    cases P with
    | zero => exact Eventually.of_forall fun _ => rfl
    | some x y h =>
      filter_upwards [fixes_eventually K Ω x, fixes_eventually K Ω y] with σ hx hy
      exact Point.some.injEq .. |>.mpr ⟨hx, hy⟩
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ => ?_
  have h' : Tendsto (fun σ => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [h'.eventually h] with σ hσ
  simpa only [← act_mul, mul_inv_cancel_left] using congrArg (act E τ) hσ

/-- Continuous (`IsLocallyConstant`) crossed homomorphisms. -/
def cocycles : AddSubgroup (Gal(Ω/K) → Points E Ω) where
  carrier := {a | IsLocallyConstant a ∧ ∀ σ τ, a (σ * τ) = a σ + act E σ (a τ)}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, fun σ τ => by
    simp only [Pi.add_apply, ha.2, hb.2, map_add]; abel⟩
  neg_mem' ha := ⟨ha.1.neg, fun σ τ => by
    simp only [Pi.neg_apply, ha.2, map_neg]; abel⟩

def coboundary : Points E Ω →+ cocycles E K Ω where
  toFun P := ⟨fun σ => act E σ P - P,
    (continuous_action E K Ω P).comp (· - P),
    fun σ τ => by beta_reduce; rw [act_mul, map_sub]; abel⟩
  map_zero' := Subtype.ext (funext fun σ => by
    change act E σ 0 - 0 = 0
    rw [map_zero, sub_zero])
  map_add' P Q := Subtype.ext (funext fun σ => by
    change act E σ (P + Q) - (P + Q) = (act E σ P - P) + (act E σ Q - Q)
    rw [map_add]; abel)

/-- H¹ = crossed homomorphisms / principal crossed homomorphisms. -/
abbrev H1 := (cocycles E K Ω) ⧸ (coboundary E K Ω).range

end Cohomology

section Localization

variable (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K]
  {Ω : Type} [Field Ω] [CharZero Ω] [Algebra K Ω]
  (i : Qbar →ₐ[ℚ] Ω)

/-- Absolute Galois group map induced by the embedding `i`. -/
def resG (i : Qbar →ₐ[ℚ] Ω) : Gal(Ω/K) →* Gal(Qbar/ℚ) := by
  letI := i.toRingHom.toAlgebra
  exact (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Ω)
    Qbar).comp
      { toFun := fun σ => σ.restrictScalars ℚ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }

lemma resG_spec (σ : Gal(Ω/K)) (x : Qbar) : i (resG K i σ x) = σ (i x) := by
  let := i.toRingHom.toAlgebra
  exact (σ.restrictScalars ℚ).restrictNormal_commutes _ x

variable [IsAlgClosure K Ω]

lemma resG_continuous : Continuous (resG K i) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨L, hfin, h⟩ := (krullTopology_mem_nhds_one_iff ..).1 hs
  let b := Module.finBasis ℚ L
  have hb : ∀ᶠ σ : Gal(Ω/K) in 𝓝 1, ∀ j, σ (i (b j)) = i (b j) :=
    eventually_all.2 fun _ => fixes_eventually K Ω _
  change ∀ᶠ σ in 𝓝 1, resG K i σ ∈ s
  filter_upwards [hb] with σ hσ
  have eq : ((resG K i σ).toAlgHom.comp L.val).toLinearMap = L.val.toLinearMap :=
    b.ext fun j => i.injective ((resG_spec K i σ (b j)).trans (hσ j))
  exact h ((L.mem_fixingSubgroup_iff _).2 fun x hx => DFunLike.congr_fun eq ⟨x, hx⟩)

def incl : Points E Qbar →+ Points E Ω := Point.map i

omit [IsAlgClosure K Ω] in
lemma equivariance (σ : Gal(Ω/K)) (P : Points E Qbar) :
    incl E i (act E (resG K i σ) P) = act E σ (incl E i P) := by
  cases P
  · rfl
  · exact (Point.some.injEq ..).mpr ⟨resG_spec .., resG_spec ..⟩

def resZ : cocycles E ℚ Qbar →+ cocycles E K Ω where
  toFun a := ⟨fun σ => incl E i (a.val (resG K i σ)),
    (a.property.1.comp_continuous (resG_continuous K i)).comp _,
    fun σ τ => by beta_reduce; rw [map_mul, a.property.2, map_add, equivariance]⟩
  map_zero' := Subtype.ext (funext fun _ => (incl E i).map_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => (incl E i).map_add _ _)

lemma resZ_coboundary (P : Points E Qbar) :
    resZ E K i (coboundary E ℚ Qbar P) = coboundary E K Ω (incl E i P) := by
  apply Subtype.ext; funext σ
  change incl E i (act E (resG K i σ) P - P) = act E σ (incl E i P) - incl E i P
  rw [map_sub, equivariance]

/-- Localization: pull back crossed homomorphisms and apply the map on points. -/
def res : H1 E ℚ Qbar →+ H1 E K Ω :=
  QuotientAddGroup.map _ _ (resZ E K i) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨incl E i P, (resZ_coboundary E K i P).symm⟩)

end Localization

/-- Choose an embedding into each local algebraic closure. -/
def embedding (K : Type) [Field K] [CharZero K] :
    Qbar →ₐ[ℚ] AlgebraicClosure K :=
  IsAlgClosed.lift

abbrev LocalH1 (E : WeierstrassCurve ℚ) (K : Type) [Field K] [CharZero K] :=
  H1 E K (AlgebraicClosure K)

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Localization at all places of ℚ. -/
def localization (E : WeierstrassCurve ℚ) :
    H1 E ℚ Qbar →+ LocalH1 E ℝ × (∀ p : Nat.Primes, LocalH1 E (Padic p.val)) :=
  (res E ℝ (embedding ℝ)).prod
    (AddMonoidHom.pi fun p => res E (Padic p.val) (embedding (Padic p.val)))

end Galois

open scoped Classical

/-- The Tate–Shafarevich group as a subgroup of H¹. -/
def Sha (E : WeierstrassCurve ℚ) : AddSubgroup (Galois.H1 E ℚ Qbar) :=
  (Galois.localization E).ker

def MainStatement : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Finite (Sha E)

end OAI.NumberTheory.ShaFiniteness
