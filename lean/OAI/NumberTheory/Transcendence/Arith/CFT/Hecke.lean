module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Char
public import OAI.NumberTheory.Transcendence.Arith.Adele.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Relative

/-!
# Finite order Hecke characters

Characters of the idele class group with open kernel (in particular finite order),
valued in our fixed algebraic closure `qbar`.
Euler values use uniformizers (not inverse), at ramified places set to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Filter Topology NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Finite order Hecke character, in the language of ideles. -/
structure Hecke extends Char (Idele K) where
  principal : ∀ x, toChar (Idele.diag x) = 1

namespace Hecke

variable {K} (ψ : Hecke K)

lemma injective_toChar : Function.Injective (toChar (K := K)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

instance : FunLike (Hecke K) (Idele K) qbar where
  coe ψ := ψ.toChar
  coe_injective _ _ h := injective_toChar (DFunLike.coe_injective h)

instance : MonoidHomClass (Hecke K) (Idele K) qbar where
  map_one ψ := map_one ψ.toChar
  map_mul ψ := map_mul ψ.toChar

@[simp] lemma coe_toChar : (ψ.toChar : Idele K → qbar) = ψ := rfl

@[ext] lemma ext {ψ η : Hecke K} (h : ∀ x, ψ x = η x) : ψ = η := DFunLike.ext _ _ h

@[simp] lemma apply_diag (x : Kˣ) : ψ (Idele.diag x) = 1 := ψ.principal x

lemma mem_ker {x : Idele K} : x ∈ ψ.ker ↔ ψ x = 1 := Iff.rfl

@[simp] lemma ne_zero (x : Idele K) : ψ x ≠ 0 := ψ.toChar.ne_zero x

lemma locallyConstant : IsLocallyConstant ψ := ψ.toChar.locallyConstant

@[fun_prop] lemma continuous : Continuous ψ := ψ.locallyConstant.continuous

instance : One (Hecke K) := ⟨⟨1, by simp⟩⟩
instance : Mul (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar * η.toChar, by simp⟩⟩
instance : Inv (Hecke K) := ⟨fun ψ => ⟨ψ.toChar⁻¹, by simp⟩⟩
instance : Div (Hecke K) := ⟨fun ψ η => ⟨ψ.toChar / η.toChar, by simp⟩⟩
instance : Pow (Hecke K) ℕ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : Pow (Hecke K) ℤ := ⟨fun ψ n => ⟨ψ.toChar ^ n, by simp⟩⟩
instance : CommGroup (Hecke K) :=
  injective_toChar.commGroup toChar rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `toChar` as a multiplicative homomorphism. -/
def toCharHom : Hecke K →* Char (Idele K) where
  toFun := toChar
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma orderOf_toChar : orderOf ψ.toChar = orderOf ψ :=
  orderOf_injective toCharHom injective_toChar _

@[simp] lemma one_apply (x : Idele K) : (1 : Hecke K) x = 1 := rfl
@[simp] lemma mul_apply (η : Hecke K) (x : Idele K) : (ψ * η) x = ψ x * η x := rfl
@[simp] lemma inv_apply (x : Idele K) : (ψ⁻¹) x = (ψ x)⁻¹ := rfl
@[simp] lemma div_apply (η : Hecke K) (x : Idele K) : (ψ / η) x = ψ x / η x :=
  ψ.toChar.div_apply η.toChar x
@[simp] lemma pow_apply (n : ℕ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.pow_apply n x
@[simp] lemma zpow_apply (n : ℤ) (x : Idele K) : (ψ ^ n) x = ψ x ^ n :=
  ψ.toChar.zpow_apply n x

/-- Evaluation at an idele. -/
def eval (x : Idele K) : Hecke K →* qbar := (Char.eval x).comp toCharHom

@[simp] lemma eval_apply (x : Idele K) : eval x ψ = ψ x := rfl

@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Hecke K) (x : Idele K) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := map_prod (eval x) ..

/-- Local character. -/
def component (v : Place K) : Char v.Completionˣ :=
  ψ.toChar.comp (Idele.single v) (Idele.continuous_single v)

lemma component_apply (v : Place K) (x) : ψ.component v x = ψ (Idele.single v x) := rfl

/-- Component map. -/
def componentHom (v : Place K) : Hecke K →* Char v.Completionˣ where
  toFun ψ := ψ.component v
  map_one' := Char.ext fun _ => rfl
  map_mul' _ _ := Char.ext fun _ => rfl

section
variable (η : Hecke K) (v : Place K)
@[simp] lemma component_one : (1 : Hecke K).component v = 1 := map_one (componentHom v)
@[simp] lemma component_mul :
    (ψ * η).component v = ψ.component v * η.component v := map_mul (componentHom v) ..
@[simp] lemma component_inv : (ψ⁻¹).component v = (ψ.component v)⁻¹ :=
  map_inv (componentHom v) ψ
@[simp] lemma component_div :
    (ψ / η).component v = ψ.component v / η.component v := map_div (componentHom v) ..
@[simp] lemma component_pow (n : ℕ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_pow (componentHom v) ..
@[simp] lemma component_zpow (n : ℤ) :
    (ψ ^ n).component v = ψ.component v ^ n := map_zpow (componentHom v) ..
end

/-- Value at minus one at an archimedean place. -/
def parity (v : InfinitePlace K) : qbar := ψ.component (.inf v) (-1)

lemma parity_eq_or (v : InfinitePlace K) :
    ψ.parity v = 1 ∨ ψ.parity v = -1 := by
  rw [parity, ← mul_self_eq_one_iff, ← map_mul]
  simp

open Place

/-- Unramified at a finite place, i.e. trivial on local units. -/
def Unramified (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, ψ.component (fin v) x = 1

/-- Value on uniformizer when unramified; zero otherwise. -/
def euler (v : FinPlace K) : qbar :=
  if ψ.Unramified v then ψ.component (fin v) v.uniformizer else 0

section
variable {ψ} {v : FinPlace K}

lemma unramified_iff :
    ψ.Unramified v ↔ ∀ x, v.ord x = 0 → ψ.component (fin v) x = 1 := by
  simp [Unramified, FinPlace.ord_eq_iff]

lemma euler_ne_zero : ψ.euler v ≠ 0 ↔ ψ.Unramified v := by simp [euler]

lemma Unramified.euler_eq (h : ψ.Unramified v) :
    ψ.euler v = ψ.component (fin v) v.uniformizer := ite_eq_left h

lemma Unramified.component_eq (h : ψ.Unramified v) (x) :
    ψ.component (fin v) x = ψ.euler v ^ v.ord x := by
  rw [h.euler_eq, ← map_zpow, ← div_eq_one_iff_eq ((ψ.component _).ne_zero _), ← map_div]
  apply unramified_iff.mp h
  change Multiplicative.toAdd (v.ordHom _) = 0
  rw [map_div, map_zpow, toAdd_div, toAdd_zpow]
  change v.ord x - _ • v.ord v.uniformizer = 0
  simp

@[simp] lemma unramified_one : (1 : Hecke K).Unramified v := by simp [Unramified]

@[simp] lemma euler_one : (1 : Hecke K).euler v = 1 := by simp [euler]

@[simp] lemma unramified_inv : (ψ⁻¹).Unramified v ↔ ψ.Unramified v := by simp [Unramified]

lemma Unramified.mul {η : Hecke K} (h : ψ.Unramified v) (k : η.Unramified v) :
    (ψ * η).Unramified v := by intro x hx; simp [h x hx, k x hx]

lemma Unramified.mul_iff (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).Unramified v ↔ η.Unramified v :=
  ⟨fun h' => inv_mul_cancel_left ψ η ▸ (unramified_inv.mpr h).mul h', h.mul⟩

lemma Unramified.euler_mul (h : ψ.Unramified v) (η : Hecke K) :
    (ψ * η).euler v = ψ.euler v * η.euler v := by
  by_cases k : η.Unramified v <;> simp [euler, h.mul_iff, h, k]

@[simp] lemma euler_inv : (ψ⁻¹).euler v = (ψ.euler v)⁻¹ := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

lemma Unramified.pow (h : ψ.Unramified v) (n : ℕ) : (ψ ^ n).Unramified v := by
  intro x hx; simp [h x hx]

lemma Unramified.euler_pow (h : ψ.Unramified v) (n : ℕ) :
    (ψ ^ n).euler v = ψ.euler v ^ n := by simp [euler, h, h.pow]

end

/-- Action on character values. -/
def twist (σ : GQ) : Hecke K where
  toChar := ψ.toChar.twist σ
  principal := by simp

@[simp] lemma twist_apply (σ : GQ) (x : Idele K) : ψ.twist σ x = σ (ψ x) := rfl

@[simp] lemma component_twist (σ : GQ) (v : Place K) :
    (ψ.twist σ).component v = (ψ.component v).twist σ := Char.ext fun _ => rfl

@[simp] lemma unramified_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).Unramified v ↔ ψ.Unramified v := by simp [Unramified]

@[simp] lemma euler_twist (σ : GQ) (v : FinPlace K) :
    (ψ.twist σ).euler v = σ (ψ.euler v) := by
  by_cases h : ψ.Unramified v <;> simp [euler, h]

end Hecke
end OAI.NumberTheory.Transcendence.Arith.CFT
