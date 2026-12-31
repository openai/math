module

public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.FRep.Basic
public import OAI.NumberTheory.Langlands.FRep.Continuous
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Semiring of parameters

Direct sums, tensor products, duals, lines, external tensors; character, dimension.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {ι : Type*}

section

variable (P Q : Param G) (f : H →ₜ* G)

/-! ## Semiring -/

instance : Zero (Param G) where
  zero := ⟨0, 0, FRep.isContinuous_zero, FRep.char_zero⟩

instance : One (Param G) where
  one := ⟨1, 1, FRep.isContinuous_one, FRep.char_one⟩

instance : Add (Param G) where
  add P Q := ⟨P.char + Q.char, P.rep.prod Q.rep,
    P.isContinuous_rep.prod Q.isContinuous_rep, by simp⟩

instance : Mul (Param G) where
  mul P Q := ⟨P.char * Q.char, P.rep.tensor Q.rep,
    P.isContinuous_rep.tensor Q.isContinuous_rep, by simp⟩

@[simp] theorem char_zero : (0 : Param G).char = 0 := rfl

@[simp] theorem char_one : (1 : Param G).char = 1 := rfl

@[simp] theorem char_add : (P + Q).char = P.char + Q.char := rfl

@[simp] theorem char_mul : (P * Q).char = P.char * Q.char := rfl

instance : CommSemiring (Param G) where
  nsmul := nsmulRec
  add_assoc a b c := ext (add_assoc a.char b.char c.char)
  zero_add a := ext (zero_add a.char)
  add_zero a := ext (add_zero a.char)
  add_comm a b := ext (add_comm a.char b.char)
  mul_assoc a b c := ext (mul_assoc a.char b.char c.char)
  one_mul a := ext (one_mul a.char)
  mul_one a := ext (mul_one a.char)
  zero_mul a := ext (zero_mul a.char)
  mul_zero a := ext (mul_zero a.char)
  left_distrib a b c := ext (mul_add a.char b.char c.char)
  right_distrib a b c := ext (add_mul a.char b.char c.char)
  mul_comm a b := ext (mul_comm a.char b.char)

instance : IsCancelAdd (Param G) := char_injective.isCancelAdd char char_add

instance : Inhabited (Param G) := ⟨0⟩

/-- The character homomorphism. -/
def charHom : Param G →+* (G → ℂ) where
  toFun := char
  map_zero' := rfl
  map_one' := rfl
  map_add' := char_add
  map_mul' := char_mul

@[simp] theorem charHom_apply : charHom P = P.char := rfl

@[simp] theorem char_sum (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).char = ∑ i ∈ t, (p i).char :=
  map_sum charHom p t

@[simp] theorem char_multiset_sum (s : Multiset (Param G)) :
    s.sum.char = (s.map char).sum :=
  map_multiset_sum charHom s

@[simp] theorem char_nsmul (n : ℕ) : (n • P).char = n • P.char :=
  map_nsmul charHom n P

@[simp] theorem char_natCast (n : ℕ) : (n : Param G).char = n :=
  map_natCast charHom n

@[simp] theorem char_pow (n : ℕ) : (P ^ n).char = P.char ^ n :=
  map_pow charHom P n

/-! ## Characters, determinants and dimensions -/

theorem char_mul_comm (g h : G) : P.char (g * h) = P.char (h * g) := by
  simpa only [P.char_rep] using P.rep.char_mul_comm g h

theorem char_conj (g h : G) : P.char (g * h * g⁻¹) = P.char h := by
  simpa only [P.char_rep] using P.rep.char_conj g h

theorem char_conj' (g h : G) : P.char (g⁻¹ * h * g) = P.char h := by
  simpa only [P.char_rep] using P.rep.char_conj' g h

@[continuity, fun_prop] theorem continuous_char : Continuous P.char := by
  simpa only [P.char_rep] using P.isContinuous_rep.continuous_char

@[continuity, fun_prop] theorem continuous_det : Continuous P.det :=
  P.isContinuous_rep.continuous_det

/-- Determinant as a continuous character into the units. -/
def detUnit : G →ₜ* ℂˣ where
  toMonoidHom := P.det.toHomUnits
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr P.continuous_det

@[simp] theorem coe_detUnit (g : G) : (P.detUnit g : ℂ) = P.det g := rfl

theorem det_ne_zero (g : G) : P.det g ≠ 0 := (P.detUnit g).ne_zero

@[simp] theorem dim_rep : P.rep.dim = P.dim := rfl

@[simp] theorem det_rep : P.rep.det = P.det := rfl

@[simp] theorem roots_rep : P.rep.roots = P.roots := rfl

@[simp] theorem char_one_group : P.char 1 = P.dim := by
  simpa only [P.char_rep, dim_rep] using P.rep.char_one_group

theorem dim_eq_of_char (n : ℕ) (h : P.char 1 = n) : P.dim = n :=
  Nat.cast_injective (R := ℂ) (P.char_one_group.symm.trans h)

@[simp] theorem dim_zero : (0 : Param G).dim = 0 :=
  dim_eq_of_char _ _ (by simp only [char_zero, Pi.zero_apply, Nat.cast_zero])

@[simp] theorem dim_one : (1 : Param G).dim = 1 :=
  dim_eq_of_char _ _ (by simp only [char_one, Pi.one_apply, Nat.cast_one])

@[simp] theorem dim_add : (P + Q).dim = P.dim + Q.dim :=
  dim_eq_of_char _ _ (by rw [char_add, Pi.add_apply, Nat.cast_add, char_one_group, char_one_group])

@[simp] theorem dim_mul : (P * Q).dim = P.dim * Q.dim :=
  dim_eq_of_char _ _ (by rw [char_mul, Pi.mul_apply, Nat.cast_mul, char_one_group, char_one_group])

/-- Dimension homomorphism. -/
def dimHom : Param G →+* ℕ where
  toFun := dim
  map_zero' := dim_zero
  map_one' := dim_one
  map_add' := dim_add
  map_mul' := dim_mul

@[simp] theorem dimHom_apply : dimHom P = P.dim := rfl

@[simp] theorem dim_sum (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).dim = ∑ i ∈ t, (p i).dim :=
  map_sum dimHom p t

@[simp] theorem dim_multiset_sum (s : Multiset (Param G)) :
    s.sum.dim = (s.map dim).sum :=
  map_multiset_sum dimHom s

@[simp] theorem dim_nsmul (n : ℕ) : (n • P).dim = n * P.dim :=
  map_nsmul dimHom n P

@[simp] theorem dim_natCast (n : ℕ) : (n : Param G).dim = n :=
  map_natCast dimHom n

@[simp] theorem dim_pow (n : ℕ) : (P ^ n).dim = P.dim ^ n :=
  map_pow dimHom P n

@[simp] theorem dim_eq_zero_iff : P.dim = 0 ↔ P = 0 := by
  constructor
  · intro h
    apply ext
    have e : P.rep.Iso 0 := P.rep.iso_zero_iff.mpr h
    rw [← char_rep, e.char, FRep.char_zero, char_zero]
  · rintro rfl
    exact dim_zero

theorem dim_pos_iff : 0 < P.dim ↔ P ≠ 0 :=
  Nat.pos_iff_ne_zero.trans (not_congr P.dim_eq_zero_iff)

instance : Nontrivial (Param G) :=
  ⟨1, 0, (dim_pos_iff _).mp (by simp)⟩

instance : NoZeroDivisors (Param G) where
  eq_zero_or_eq_zero_of_mul_eq_zero {P Q} h := by
    simpa using congr_arg dim h

/-! ## Restriction -/

@[simp] theorem comp_zero : (0 : Param G).comp f = 0 := rfl

@[simp] theorem comp_one : (1 : Param G).comp f = 1 := rfl

@[simp] theorem comp_add : (P + Q).comp f = P.comp f + Q.comp f := rfl

@[simp] theorem comp_mul : (P * Q).comp f = P.comp f * Q.comp f := rfl

/-- `comp` as a semiring homomorphism. -/
def compHom : Param G →+* Param H where
  toFun P := P.comp f
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem compHom_apply : compHom f P = P.comp f := rfl

@[simp] theorem comp_sum (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).comp f = ∑ i ∈ t, (p i).comp f :=
  map_sum (compHom f) p t

@[simp] theorem comp_multiset_sum (s : Multiset (Param G)) :
    s.sum.comp f = (s.map (·.comp f)).sum :=
  map_multiset_sum (compHom f) s

@[simp] theorem comp_nsmul (n : ℕ) : (n • P).comp f = n • P.comp f :=
  map_nsmul (compHom f) n P

@[simp] theorem comp_natCast (n : ℕ) : (n : Param G).comp f = n :=
  map_natCast (compHom f) n

@[simp] theorem comp_pow (n : ℕ) : (P ^ n).comp f = P.comp f ^ n :=
  map_pow (compHom f) P n

@[simp] theorem dim_comp : (P.comp f).dim = P.dim :=
  dim_eq_of_char _ _ (by rw [char_comp, map_one, char_one_group])

theorem comp_injective_of_denseRange (h : DenseRange f) :
    Function.Injective (fun P : Param G => P.comp f) := by
  intro P Q e
  apply ext
  apply h.equalizer P.continuous_char Q.continuous_char
  exact congr_arg char e

end

/-! ## Duality -/

section Dual

variable [ContinuousInv G] (P Q : Param G) (f : H →ₜ* G)

/-- Contragredient. -/
def dual (P : Param G) : Param G where
  char g := P.char g⁻¹
  isChar := ⟨P.rep.dual, P.isContinuous_rep.dual, by ext; simp⟩

@[simp] theorem char_dual (g : G) : P.dual.char g = P.char g⁻¹ := rfl

@[simp] theorem dual_zero : (0 : Param G).dual = 0 := rfl

@[simp] theorem dual_one : (1 : Param G).dual = 1 := rfl

@[simp] theorem dual_add : (P + Q).dual = P.dual + Q.dual := rfl

@[simp] theorem dual_mul : (P * Q).dual = P.dual * Q.dual := rfl

/-- `dual` as a semiring homomorphism. -/
def dualHom : Param G →+* Param G where
  toFun P := P.dual
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem dualHom_apply : dualHom P = P.dual := rfl

@[simp] theorem dual_sum (t : Finset ι) (p : ι → Param G) :
    (∑ i ∈ t, p i).dual = ∑ i ∈ t, (p i).dual :=
  map_sum dualHom p t

@[simp] theorem dual_multiset_sum (s : Multiset (Param G)) :
    s.sum.dual = (s.map dual).sum :=
  map_multiset_sum dualHom s

@[simp] theorem dual_nsmul (n : ℕ) : (n • P).dual = n • P.dual :=
  map_nsmul dualHom n P

@[simp] theorem dual_natCast (n : ℕ) : (n : Param G).dual = n :=
  map_natCast dualHom n

@[simp] theorem dual_pow (n : ℕ) : (P ^ n).dual = P.dual ^ n :=
  map_pow dualHom P n

@[simp] theorem dual_dual : P.dual.dual = P := by
  apply ext
  funext g
  rw [char_dual, char_dual, inv_inv]

theorem dual_involutive : Function.Involutive (dual (G := G)) := dual_dual

@[simp] theorem dual_inj : P.dual = Q.dual ↔ P = Q :=
  dual_involutive.injective.eq_iff

@[simp] theorem dim_dual : P.dual.dim = P.dim :=
  dim_eq_of_char _ _ (by rw [char_dual, inv_one, char_one_group])

theorem dual_comp [ContinuousInv H] : (P.comp f).dual = P.dual.comp f := by
  apply ext
  funext g
  rw [char_dual, char_comp, char_comp, char_dual, map_inv]

end Dual

/-! ## Lines -/

variable (P Q : Param G) (f : H →ₜ* G)

/-- Parameter of a continuous character. -/
def line (χ : G →ₜ* ℂ) : Param G where
  char := χ
  isChar := ⟨FRep.line χ, (FRep.isContinuous_line_iff _).mpr χ.continuous,
    funext (FRep.char_line χ.toMonoidHom)⟩

@[simp] theorem char_line (χ : G →ₜ* ℂ) : (line χ).char = χ := rfl

@[simp] theorem dim_line (χ : G →ₜ* ℂ) : (line χ).dim = 1 :=
  dim_eq_of_char _ _ (by rw [char_line, map_one, Nat.cast_one])

theorem line_injective : Function.Injective (line (G := G)) := fun _ _ h =>
  DFunLike.coe_injective (congr_arg char h)

@[simp] theorem line_one : line (G := G) 1 = 1 := rfl

@[simp] theorem line_mul (χ ψ : G →ₜ* ℂ) : line (χ * ψ) = line χ * line ψ := rfl

@[simp] theorem comp_line (χ : G →ₜ* ℂ) : (line χ).comp f = line (χ.comp f) := rfl

theorem line_mul_dual [ContinuousInv G] (χ : G →ₜ* ℂ) : line χ * (line χ).dual = 1 := by
  apply ext
  funext g
  change χ g * χ g⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

/-- Same constructor for a units-valued character. -/
def lineUnit (χ : G →ₜ* ℂˣ) : Param G :=
  line ⟨(Units.coeHom ℂ).comp χ, Units.continuous_val.comp χ.continuous⟩

variable (χ ψ : G →ₜ* ℂˣ)

@[simp] theorem char_lineUnit (g : G) : (lineUnit χ).char g = χ g := rfl

@[simp] theorem dim_lineUnit : (lineUnit χ).dim = 1 :=
  dim_line _

theorem lineUnit_injective : Function.Injective (lineUnit (G := G)) :=
  fun _ _ h => ContinuousMonoidHom.ext fun g => Units.ext (congr_fun (congr_arg char h) g)

@[simp] theorem lineUnit_one : lineUnit (G := G) 1 = 1 := rfl

@[simp] theorem lineUnit_mul : lineUnit (χ * ψ) = lineUnit χ * lineUnit ψ := rfl

@[simp] theorem dual_lineUnit [ContinuousInv G] : (lineUnit χ).dual = lineUnit χ⁻¹ := by
  apply ext
  funext g
  rw [char_dual, char_lineUnit, map_inv]
  rfl

@[simp] theorem comp_lineUnit : (lineUnit χ).comp f = lineUnit (χ.comp f) := rfl

/-! ## External tensor -/

open ContinuousMonoidHom

/-- External tensor product. -/
def box (P : Param G) (R : Param H) : Param (G × H) :=
  P.comp (fst G H) * R.comp (snd G H)

variable (R S : Param H)

@[simp] theorem char_box (x : G × H) :
    (P.box R).char x = P.char x.1 * R.char x.2 := rfl

@[simp] theorem dim_box : (P.box R).dim = P.dim * R.dim := by
  rw [box, dim_mul, dim_comp, dim_comp]

@[simp] theorem box_zero : P.box (0 : Param H) = 0 := by
  rw [box, comp_zero, mul_zero]

@[simp] theorem zero_box : (0 : Param G).box R = 0 := by
  rw [box, comp_zero, zero_mul]

@[simp] theorem box_add : P.box (R + S) = P.box R + P.box S := by
  simp only [box, comp_add, mul_add]

@[simp] theorem add_box : (P + Q).box R = P.box R + Q.box R := by
  simp only [box, comp_add, add_mul]

theorem box_one : P.box (1 : Param H) = P.comp (fst G H) := by
  rw [box, comp_one, mul_one]

theorem one_box : (1 : Param G).box R = R.comp (snd G H) := by
  rw [box, comp_one, one_mul]

@[simp] theorem one_box_one : (1 : Param G).box (1 : Param H) = 1 := by
  rw [one_box, comp_one]

theorem box_mul_box : P.box R * Q.box S = (P * Q).box (R * S) := by
  simp only [box, comp_mul]
  exact mul_mul_mul_comm _ _ _ _

@[simp] theorem dual_box [ContinuousInv G] [ContinuousInv H] :
    (P.box R).dual = P.dual.box R.dual := by
  rw [box, dual_mul, dual_comp, dual_comp, box]

@[simp] theorem box_comp_prodMap {G' H' : Type*} [Group G'] [Group H']
    [TopologicalSpace G'] [TopologicalSpace H']
    (f : G' →ₜ* G) (g : H' →ₜ* H) :
    (P.box R).comp (f.prodMap g) = (P.comp f).box (R.comp g) := rfl

end OAI.NumberTheory.Langlands.Param

namespace OAI.NumberTheory.Langlands.FRep

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {X Y : FRep ℂ G}

theorem Iso.toParam (e : X.Iso Y) (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    X.toParam hx = Y.toParam hy :=
  Param.ext e.char

@[simp] theorem dim_toParam (hx : X.IsContinuous) :
    (X.toParam hx).dim = X.dim :=
  Param.dim_eq_of_char _ _ X.char_one_group

@[simp] theorem toParam_zero : (0 : FRep ℂ G).toParam isContinuous_zero = 0 :=
  Param.ext char_zero

@[simp] theorem toParam_one : (1 : FRep ℂ G).toParam isContinuous_one = 1 :=
  Param.ext char_one

theorem toParam_prod (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    (X.prod Y).toParam (hx.prod hy) = X.toParam hx + Y.toParam hy :=
  Param.ext (X.char_prod Y)

theorem toParam_tensor (hx : X.IsContinuous) (hy : Y.IsContinuous) :
    (X.tensor Y).toParam (hx.tensor hy) = X.toParam hx * Y.toParam hy :=
  Param.ext (X.char_tensor Y)

theorem toParam_dual [ContinuousInv G] (hx : X.IsContinuous) :
    X.dual.toParam hx.dual = (X.toParam hx).dual :=
  Param.ext (funext X.char_dual)

theorem toParam_comp (hx : X.IsContinuous) (f : H →ₜ* G) :
    (X.comp f).toParam (hx.comp _ f.continuous) = (X.toParam hx).comp f := rfl

theorem toParam_twist (hx : X.IsContinuous) (χ : G →ₜ* ℂ) :
    (X.twist χ).toParam (hx.twist _ χ.continuous) = Param.line χ * X.toParam hx :=
  Param.ext (funext (X.char_twist χ))

theorem toParam_line (χ : G →ₜ* ℂ) :
    (line χ.toMonoidHom).toParam ((isContinuous_line_iff _).mpr χ.continuous) = Param.line χ :=
  Param.ext (funext (char_line χ.toMonoidHom))

theorem toParam_pi {ι : Type} [Fintype ι] {X : ι → FRep ℂ G}
    (h : ∀ i, (X i).IsContinuous) :
    (pi X).toParam (isContinuous_pi h) = ∑ i, (X i).toParam (h i) := by
  apply Param.ext
  simp only [char_toParam, char_pi, Param.char_sum]

end OAI.NumberTheory.Langlands.FRep
