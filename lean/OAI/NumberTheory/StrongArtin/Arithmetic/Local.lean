module
public import OAI.NumberTheory.StrongArtin.Arithmetic.Sub
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.StrongArtin.Arithmetic.Fields


@[expose] public section
set_option autoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.StrongArtin

inductive Spot : Type
  | fin (p : Nat.Primes)
  | inf
deriving DecidableEq, Inhabited

namespace Spot
instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.prop⟩

/-- The underlying completion ℚₚ or ℝ. -/
def base : Spot → Type
  | .fin p => ℚ_[p.val]
  | .inf => ℝ

instance instNormedBase (p : Spot) : NontriviallyNormedField p.base := by
  cases p <;> unfold base <;> infer_instance

instance (p : Spot) : ProperSpace p.base := by
  cases p
  case fin p => exact (inferInstance : ProperSpace ℚ_[p.val])
  · exact (inferInstance : ProperSpace ℝ)

instance (p : Spot) : CharZero p.base := by
  cases p
  case fin p => exact (inferInstance : CharZero ℚ_[p.val])
  · exact (inferInstance : CharZero ℝ)

structure BarData (p : Spot) where
  carrier : Type
  [field : NontriviallyNormedField carrier]
  [algebra : NormedAlgebra p.base carrier]
  [closed : IsAlgClosed carrier]
  [alg : Algebra.IsAlgebraic p.base carrier]

namespace BarData
attribute [local instance] field algebra

opaque finite (p : Nat.Primes) : BarData (.fin p) := {
  carrier := PadicAlgCl p.val
  algebra := (inferInstance : NormedAlgebra ℚ_[p.val] _)
  alg := (inferInstance : Algebra.IsAlgebraic ℚ_[p.val] _)
}

def get : ∀ (p : Spot), BarData p
  | .fin p => finite p
  | .inf => {
    carrier := ℂ
    algebra := (inferInstance : NormedAlgebra ℝ ℂ)
    alg := (inferInstance : Algebra.IsAlgebraic ℝ ℂ)
  }

end BarData

/-- A chosen algebraic closure of the base carrying the unique extended norm. -/
def bar (p : Spot) := (BarData.get p).carrier

instance (p : Spot) : NontriviallyNormedField p.bar := (BarData.get p).field
instance (p : Spot) : NormedAlgebra p.base p.bar := (BarData.get p).algebra
instance (p : Spot) : IsAlgClosed p.bar := (BarData.get p).closed
instance (p : Spot) : Algebra.IsAlgebraic p.base p.bar := (BarData.get p).alg

instance (p : Spot) : CharZero p.bar :=
  (RingHom.charZero_iff (algebraMap p.base p.bar).injective).mp inferInstance
instance (p : Spot) : IsAlgClosure p.base p.bar where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

abbrev G (p : Spot) := Gal(p.bar / p.base)

end Spot

/-- Finite extensions of the completion at a spot, represented by concrete subfields of
a fixed algebraic closure. -/
inductive Local : Spot → Type
  | fin {p : Nat.Primes} (F : FinSub (Spot.fin p).base (Spot.fin p).bar) : Local (.fin p)
  | real : Local .inf
  | complex : Local .inf

namespace Local
variable {p : Spot}

/-- Carrier. Definitional equalities with ℝ and ℂ live at default transparency. -/
def Val : Local p → Type
  | .fin F => F.sub
  | .real => ℝ
  | .complex => ℂ

instance : CoeSort (Local p) Type := ⟨Val⟩

variable (F : Local p)

instance : NormedField F := by
  induction F
  case fin F => exact (inferInstance : NormedField F.sub)
  case real => exact (inferInstance : NormedField ℝ)
  case complex => exact (inferInstance : NormedField ℂ)

instance : NormedAlgebra p.base F := by
  induction F
  case fin p F => exact (inferInstance : NormedAlgebra (Spot.fin p).base F.sub)
  case real => exact (inferInstance : NormedAlgebra ℝ ℝ)
  case complex => exact (inferInstance : NormedAlgebra ℝ ℂ)

instance : NontriviallyNormedField F where
  non_trivial := by
    obtain ⟨x,h⟩ := @NontriviallyNormedField.non_trivial p.base _
    exact ⟨algebraMap p.base F x, by simpa⟩

instance : Algebra F p.bar := by
  induction F
  case fin p F => exact (inferInstance : Algebra F.sub (Spot.fin p).bar)
  case real => exact (inferInstance : Algebra ℝ ℂ)
  case complex => exact (inferInstance : Algebra ℂ ℂ)

instance : IsScalarTower p.base F p.bar := .of_algebraMap_eq' (by induction F <;> rfl)

private theorem norm_bar (x : F) : ‖algebraMap F p.bar x‖ = ‖x‖ := by
  induction F
  · rfl
  · exact Complex.norm_real x
  · rfl

instance : NormedAlgebra F p.bar where
  norm_smul_le x y := by rw [Algebra.smul_def, norm_mul, norm_bar]

/-- Inclusion in the ambient algebraic closure. -/
def barEmb : F →ₐ[p.base] p.bar := IsScalarTower.toAlgHom ..

instance : CharZero F :=
  (RingHom.charZero_iff (algebraMap p.base F).injective).mp inferInstance

instance : Module.Finite p.base F := by
  induction F
  case fin F => exact F.finite
  case real => exact (inferInstance : Module.Finite ℝ ℝ)
  case complex => exact (inferInstance : Module.Finite ℝ ℂ)

instance : ProperSpace F := FiniteDimensional.proper p.base F
instance : IsAlgClosure F p.bar where
  isAlgClosed := inferInstance
  isAlgebraic := Algebra.IsAlgebraic.tower_top (K := p.base) F

instance : MeasurableSpace F := borel F
instance : BorelSpace F := ⟨rfl⟩

instance (F : Local .inf) : NormedAlgebra ℝ F :=
  (inferInstance : NormedAlgebra Spot.inf.base F)
instance (F : Local .inf) : Module.Finite ℝ F :=
  (inferInstance : Module.Finite Spot.inf.base F)

def degree : ℕ := Module.finrank p.base F
theorem degree_pos : 0 < F.degree := Module.finrank_pos

@[simp] theorem degree_real : real.degree = 1 :=
  Module.finrank_self ℝ
@[simp] theorem degree_complex : complex.degree = 2 :=
  Complex.finrank_real_complex

/-- Local module absolute value. -/
def abs : F →*₀ ℝ where
  toFun x := ‖x‖ ^ F.degree
  map_zero' := by simp [F.degree_pos.ne']
  map_one' := by simp
  map_mul' := by simp [mul_pow]

theorem abs_eq (x : F) : F.abs x = ‖x‖ ^ F.degree := rfl
theorem abs_nonneg (x : F) : 0 ≤ F.abs x := pow_nonneg (norm_nonneg _) _
theorem abs_pos {x : F} (h : x ≠ 0) : 0 < F.abs x := pow_pos (norm_pos_iff.mpr h) _

@[fun_prop] theorem continuous_abs : Continuous F.abs :=
  show Continuous (fun x : F => ‖x‖ ^ F.degree) by fun_prop

def sub : IntermediateField p.base p.bar := F.barEmb.fieldRange
def subEquiv : F ≃ₐ[p.base] F.sub :=
  AlgEquiv.ofInjectiveField _

@[simp] theorem subEquiv_apply (x : F) :
    (F.subEquiv x : p.bar) = F.barEmb x := rfl

instance : Module.Finite p.base F.sub :=
  F.subEquiv.toLinearEquiv.finiteDimensional

@[simp] theorem sub_fin {q : Nat.Primes}
    (A : FinSub (Spot.fin q).base (Spot.fin q).bar) :
    (fin A).sub = A.sub := IntermediateField.fieldRange_val _

@[simp] theorem sub_real : real.sub = ⊥ := rfl

@[simp] theorem sub_complex : complex.sub = ⊤ := by
  ext z
  exact iff_of_true ⟨z,rfl⟩ trivial

local instance : IsSimpleOrder (IntermediateField Spot.inf.base Spot.inf.bar) :=
  IntermediateField.isSimpleOrder_of_finrank_prime ℝ ℂ
    (Complex.finrank_real_complex.symm ▸ Nat.prime_two)

theorem sub_injective : Function.Injective (fun F : Local p => F.sub) := by
  intro K L h
  cases K <;> cases L <;> simp at h ⊢
  exact FinSub.sub_injective h

def localEquiv (p : Spot) : Local p ≃ FinSub p.base p.bar :=
  Equiv.ofBijective (fun F => ⟨F.sub⟩) ⟨
    fun _ _ h => sub_injective (congrArg FinSub.sub h), by
      intro A
      cases p
      · exact ⟨fin A, FinSub.sub_injective (sub_fin A)⟩
      · rcases eq_bot_or_eq_top A.sub with h|h
        · exact ⟨real, FinSub.sub_injective (sub_real.trans h.symm)⟩
        · exact ⟨complex, FinSub.sub_injective (sub_complex.trans h.symm)⟩⟩

instance : Lattice (Local p) := (localEquiv p).lattice
theorem le_iff (E : Local p) : F ≤ E ↔ F.sub ≤ E.sub := Iff.rfl

def toFinSub : Local p ≃o FinSub p.base p.bar :=
  ⟨localEquiv p, fun {_ _} => Iff.rfl⟩

@[simp] theorem sub_toFinSub : (toFinSub F).sub = F.sub := rfl

@[simp] theorem sub_toFinSub_symm (A : FinSub p.base p.bar) :
    (toFinSub.symm A).sub = A.sub :=
  congrArg FinSub.sub (toFinSub.apply_symm_apply A)

def ofSub (K : IntermediateField p.base p.bar) [Module.Finite p.base K] : Local p :=
  toFinSub.symm ⟨K⟩

@[simp] theorem sub_ofSub (K : IntermediateField p.base p.bar) [Module.Finite p.base K] :
    (ofSub K).sub = K := sub_toFinSub_symm ⟨K⟩

instance : OrderBot (Local p) where
  bot := toFinSub.symm ⊥
  bot_le E := toFinSub.le_iff_le.mp (by rw [toFinSub.apply_symm_apply]; exact bot_le)

@[simp] theorem sub_bot : (⊥ : Local p).sub = ⊥ :=
  congrArg FinSub.sub toFinSub.map_bot

@[simp] theorem sub_sup (E : Local p) : (F ⊔ E).sub = F.sub ⊔ E.sub :=
  congrArg FinSub.sub (toFinSub.map_sup F E)
@[simp] theorem sub_inf (E : Local p) : (F ⊓ E).sub = F.sub ⊓ E.sub :=
  congrArg FinSub.sub (toFinSub.map_inf F E)

/-- Local absolute Galois group inside the spot group. -/
def G : Subgroup p.G := F.sub.fixingSubgroup

abbrev Emb (E : Local p) := F →ₐ[p.base] E

instance : Inhabited (Local p) := ⟨⊥⟩

variable {F E L : Local p}

def inc (h : F ≤ E) : F.Emb E :=
  E.subEquiv.symm.toAlgHom.comp
    ((IntermediateField.inclusion h).comp F.subEquiv.toAlgHom)

@[simp] theorem barEmb_inc (h : F ≤ E) (x : F) :
    E.barEmb (inc h x) = F.barEmb x := by
  change E.barEmb (E.subEquiv.symm (IntermediateField.inclusion h (F.subEquiv x))) = _
  rw [← E.subEquiv_apply, AlgEquiv.apply_symm_apply]
  rfl

/-- A family of commutative squares exhibits the `Dᵢ` as the factors of `B ⊗[A] C`. -/
abbrev Cartesian {A B C : Local p} {ι : Type} {D : ι → Local p}
    (f : A.Emb B) (g : A.Emb C)
    (h : ∀ i, B.Emb (D i)) (k : ∀ i, C.Emb (D i)) : Prop :=
  OAI.NumberTheory.StrongArtin.Cartesian p.bar f g h k

theorem norm_map {T : Type} [NormedField T] [NormedAlgebra p.base T]
    (i : F →ₐ[p.base] T) (x : F) : ‖i x‖ = ‖x‖ := by
  have aux (y : F) (hy : y ≠ 0) : ‖i y‖ ≤ ‖y‖ := by
    by_contra! h
    let f := LinearMap.toContinuousLinearMap i.toLinearMap
    have hp := norm_pos_iff.mpr hy
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖f‖ ((one_lt_div hp).mpr h)
    rw [div_pow, lt_div_iff₀ (pow_pos hp _), ← norm_pow, ← norm_pow, ← map_pow] at hm
    exact hm.not_ge (f.le_opNorm _)
  by_cases hx : x = 0
  · simp [hx]
  apply le_antisymm (aux _ hx)
  simpa only [map_inv₀, norm_inv, inv_le_inv₀
    (norm_pos_iff.mpr ((map_ne_zero i).mpr hx)) (norm_pos_iff.mpr hx)]
    using aux x⁻¹ (inv_ne_zero hx)

theorem Emb.isometry (i : F.Emb E) : Isometry i :=
  AddMonoidHomClass.isometry_of_norm i (norm_map i)

@[fun_prop] theorem Emb.continuous (i : F.Emb E) : Continuous i :=
  i.isometry.continuous

namespace Emb
variable (i : F.Emb E)

/-- The algebra structure defined by the embedding. For use with `letI := i.normedAlgebra`
when `F` and `E` are independent local constants (to avoid conflicting instances). -/
@[implicit_reducible]
def normedAlgebra : NormedAlgebra F E where
  toAlgebra := i.toRingHom.toAlgebra
  norm_smul_le x y := by
    change ‖i x * y‖ ≤ _
    rw [norm_mul, norm_map]

theorem degree_mul_degree : F.degree * i.degree = E.degree := AlgHom.degree_mul i

theorem abs_apply (x : F) : E.abs (i x) = F.abs x ^ i.degree := by
  rw [abs_eq, abs_eq, norm_map, ← i.degree_mul_degree, pow_mul]

def units : Fˣ →ₜ* Eˣ :=
  ⟨Units.map i.toMonoidHom, Units.continuous_map i.continuous⟩

@[simp] theorem units_val (x) : (i.units x : E) = i x := rfl

@[fun_prop] theorem continuous_trace : Continuous i.trace :=
  letI := i.normedAlgebra
  haveI := i.fd
  (Algebra.trace F E).continuous_of_finiteDimensional

@[fun_prop] theorem continuous_norm : Continuous i.norm := by
  let := i.normedAlgebra
  have := i.fd
  have h : Isometry (algebraMap F p.bar) :=
    AddMonoidHomClass.isometry_of_norm _ (norm_bar F)
  apply h.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun x : E => algebraMap F p.bar (Algebra.norm F x))
  simp_rw [Algebra.norm_eq_prod_embeddings]
  exact continuous_finsetProd _ (fun σ _ => σ.toLinearMap.continuous_of_finiteDimensional)

theorem norm_norm (x : E) : ‖i.norm x‖ = ‖x‖ ^ i.degree := by
  let := i.normedAlgebra
  have := i.fd
  have := i.tower
  have h (σ : E →ₐ[F] p.bar) : ‖σ x‖ = ‖x‖ :=
    norm_map (σ.restrictScalars p.base) x
  rw [← norm_bar F]
  change ‖algebraMap F p.bar (Algebra.norm F x)‖ = ‖x‖ ^ Module.finrank F E
  rw [Algebra.norm_eq_prod_embeddings, norm_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, AlgHom.card]

theorem abs_norm (x : E) : F.abs (i.norm x) = E.abs x := by
  rw [abs_eq, abs_eq, norm_norm, ← pow_mul, Nat.mul_comm, degree_mul_degree]

def normUnits : Eˣ →ₜ* Fˣ :=
  ⟨Units.map i.norm, Units.continuous_map i.continuous_norm⟩

@[simp] theorem normUnits_val (x) :
    (i.normUnits x : F) = i.norm x := rfl

/-- Same as `AlgHom.comp`; type better supports dot notation. -/
abbrev compE (j : E.Emb L) (i : F.Emb E) : F.Emb L := AlgHom.comp j i

end Emb

end Local
end OAI.NumberTheory.StrongArtin
