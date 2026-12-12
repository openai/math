module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalOp
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalChar
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GUnits
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs

/-!
# Generic local representations and parameters
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

section Diamond

variable (q : Primes) {R : Type*} [CommMonoid R] (x y : (ZMod q)ˣ →* R)

/-- Iwahori character from residue characters. -/
def dia : I q →* R := (x.coprod y).comp (iRed q)

theorem dia_apply (g) : dia q x y g = x (iRed q g).1 * y (iRed q g).2 := rfl

theorem dia_lc : IsLocallyConstant (dia q x y) :=
  ((IsLocallyConstant.iff_continuous _).mpr (continuous_iRed q)).comp (x.coprod y)

end Diamond

section Characters

variable (q : Primes)

abbrev X := SmChar ℚ_[q]ˣ
abbrev XI := SmChar ℤ_[q]ˣ
abbrev XT := (ZMod q)ˣ →* ℂ

/-- Restrict to inertia. -/
def iner : X q →* XI q :=
  SmChar.pull _ (continuous_uq q)

/-- Extend sending uniformizer to one. -/
def byUnit : XI q →* X q :=
  SmChar.pull _ (continuous_up q)

/-- Inflate a residue character to units. -/
def tame : XT q →* XI q where
  toFun x := ⟨x.comp (rf q), ((IsLocallyConstant.iff_continuous _).mpr (continuous_rf q)).comp x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Unramified character. -/
def byFrob (a : ℂ) (ha : a ≠ 0) : X q where
  toFun u := a ^ ordq q u
  map_one' := by simp
  map_mul' u v := by rw [ordq_mul, zpow_add₀ ha]
  lc' := ((IsLocallyConstant.iff_continuous _).mpr (continuous_ordq q)).comp _

/-- Absolute value character. -/
def ν : X q :=
  byFrob q (q : ℂ)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr q.prop.ne_zero))

theorem iner_apply (α) (x) : iner q α x = α (uq q x) := rfl
theorem byUnit_apply (η) (x) : byUnit q η x = η (up q x) := rfl
theorem tame_apply (η) (x) : tame q η x = η (rf q x) := rfl
theorem byFrob_apply (a) (ha) (x) : byFrob q a ha x = a ^ ordq q x := rfl
theorem ν_apply (x) : ν q x = (q : ℂ)⁻¹ ^ ordq q x := rfl

@[simp] theorem byFrob_πq (a ha) : byFrob q a ha (πq q) = a := by simp [byFrob_apply]
@[simp] theorem byUnit_πq (η) : byUnit q η (πq q) = 1 := by simp [byUnit_apply]
@[simp] theorem ν_πq : ν q (πq q) = (q : ℂ)⁻¹ := by simp [ν_apply]

@[simp] theorem iner_byFrob (a ha) : iner q (byFrob q a ha) = 1 := by
  ext
  simp [iner_apply, byFrob_apply]

@[simp] theorem iner_ν : iner q (ν q) = 1 := iner_byFrob ..

@[simp] theorem iner_byUnit (η) : iner q (byUnit q η) = η := by
  ext
  simp [iner_apply, byUnit_apply]

theorem tame_injective : Function.Injective (tame q) := fun η θ h =>
  DFunLike.ext _ _ fun x => by
    obtain ⟨u, rfl⟩ := surjective_rf q x
    exact DFunLike.congr_fun h u

theorem X_split (α : X q) (x) :
    α x = iner q α (up q x) * α (πq q) ^ ordq q x := by
  rw [iner_apply, ← map_zpow, ← map_mul, uq_up_mul]

theorem X_ext {α β : X q} (hi : iner q α = iner q β)
    (hf : α (πq q) = β (πq q)) : α = β :=
  DFunLike.ext _ _ fun x => by
    rw [X_split q α x, X_split q β x, hi, hf]

end Characters

section PrincipalSeries

variable {q : Primes} (α β : X q)

/-- Borel inducing character (unnormalized). -/
def psChar : B q →* ℂ :=
  (ν q * α).toMonoidHom.comp (tl q) * β.toMonoidHom.comp (br q)

theorem psChar_apply (g) :
    psChar α β g = ν q (tl q g) * α (tl q g) * β (br q g) := rfl

/-- Locally constant coinduction space. -/
def psSpace : Submodule ℂ (GLq q → ℂ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (b : B q) g, f ((b : GLq q) * g) = psChar α β b * f g}
  zero_mem' := ⟨IsLocallyConstant.const 0, by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun b x => by simp [hf.2, hg.2, mul_add]⟩
  smul_mem' c f hf := ⟨hf.1.comp (c • ·), fun b x => by simp [hf.2, mul_left_comm]⟩

/-- Principal series action. -/
def psAction : Representation ℂ (GLq q) (psSpace α β) where
  toFun h :=
    { toFun := fun f => ⟨fun g => f.val (g * h),
        f.property.1.comp_continuous (continuous_id.mul continuous_const),
        fun b g => by simp only [mul_assoc, f.property.2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g =>
    congrArg f.val (mul_one g))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun x =>
    congrArg f.val (mul_assoc x g h).symm)

/-- Principal series. No condition on the parameters here. -/
abbrev PS : Rep ℂ (GLq q) := .of (psAction α β)

/-- Evaluation (point first). -/
def psEval (g : GLq q) : PS α β →ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp (psSpace α β).subtype

variable {α β}

theorem psEval_apply (g) (f : PS α β) : psEval α β g f = f.val g := rfl
theorem psEval_ρ (g h) (f : PS α β) :
    psEval α β g ((PS α β).ρ h f) = psEval α β (g * h) f := rfl

theorem ps_eval_B (f : PS α β) (b : B q) (g) :
    f.val ((b : GLq q) * g) = psChar α β b * f.val g := f.property.2 _ _

theorem ps_eval_ρ (f : PS α β) (g h) :
    ((PS α β).ρ g f).val h = f.val (h * g) := rfl

end PrincipalSeries

variable {q : Primes} (π : Rep.{0} ℂ (GLq q))

/-- Irreducible admissible and N acts nontrivially. -/
structure Generic : Prop where
  ai : π.IsAI
  nt : ∃ x v, π.ρ (n q x) v ≠ v

theorem Generic.adm {π} (h : Generic (q := q) π) : π.IsAdm := h.ai.adm
theorem Generic.irred {π} (h : Generic (q := q) π) : π.IsIrred := h.ai.irred
theorem Generic.smooth {π} (h : Generic (q := q) π) : π.IsSmooth := h.ai.smooth

/-- Twist on the determinant. -/
abbrev twist (χ : X q) : Rep ℂ (GLq q) :=
  π.twist (χ.toMonoidHom.comp Matrix.GeneralLinearGroup.det)

theorem twist_ρ (χ) (g : GLq q) : (twist π χ).ρ g = χ g.det • π.ρ g := rfl

def IsCentral (χ : X q) : Prop :=
  ∀ u v, π.ρ (z q u) v = χ u • v

def IsPS (α β : X q) : Prop := π.IsEquiv (PS α β)

def IsSt (χ : X q) : Prop :=
  ∃ f : π.Hom' (PS χ (χ / ν q)), f ≠ 0

def Super : Prop :=
  ∀ α β (f : π.Hom' (PS α β)), f = 0

/-- Parameter (ordering fixed for Steinberg). -/
def HasParam (α β : X q) : Prop := IsPS π α β ∨ (IsSt π α ∧ β = α / ν q)

end OAI.NumberTheory.Transcendence.Modularity.GLq
