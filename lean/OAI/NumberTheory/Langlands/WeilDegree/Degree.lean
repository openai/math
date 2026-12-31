module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Weil degree

Interface for a Weil group of a nonarchimedean local field. We use only the
ambient topological group, degree, residue cardinality, and compactness of
inertia here, to allow reuse for quotients and keep imports minimal.

Positive degree is **arithmetic**. Thus the cyclotomic twist uses `q ^ deg g`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A topological group with continuous degree onto ℤ, compact kernel and
a chosen residue cardinality. -/
class WeilDegree (W : Type*) [Group W] [TopologicalSpace W] extends IsTopologicalGroup W where
  /-- Residue cardinality -/
  q : ℕ
  /-- Arithmetic degree -/
  deg : W → ℤ
  one_lt_q : 1 < q
  deg_mul (g h : W) : deg (g * h) = deg g + deg h
  deg_surjective : Function.Surjective deg
  continuous_deg : Continuous deg
  compact_ker : IsCompact {g : W | deg g = 0}

namespace WeilDegree

variable (W : Type*) [Group W] [TopologicalSpace W] [WeilDegree W]

theorem q_pos : 0 < q W := Nat.zero_lt_one.trans one_lt_q

theorem q_ne_zero : q W ≠ 0 := (q_pos W).ne'

theorem cast_q_ne_zero {k : Type*} [Semiring k] [CharZero k] :
    (q W : k) ≠ 0 := Nat.cast_ne_zero.mpr (q_ne_zero W)

/-- Chosen arithmetic Frobenius lift. -/
def frob : W := (deg_surjective 1).choose

@[simp] theorem deg_frob : deg (frob W) = 1 := (deg_surjective 1).choose_spec

attribute [simp] deg_mul

@[simp] theorem deg_one : deg (1 : W) = 0 := by
  simpa using deg_mul (1 : W) 1

/-- Degree as a homomorphism. -/
def degHom : W →* Multiplicative ℤ where
  toFun g := .ofAdd (deg g)
  map_one' := by simp
  map_mul' := by simp

variable {W}

@[simp] theorem degHom_apply (g : W) : degHom W g = .ofAdd (deg g) := rfl

@[simp] theorem deg_inv (g : W) : deg g⁻¹ = -deg g :=
  congrArg Multiplicative.toAdd (map_inv (degHom W) g)

@[simp] theorem deg_div (g h : W) : deg (g / h) = deg g - deg h :=
  congrArg Multiplicative.toAdd (map_div (degHom W) g h)

@[simp] theorem deg_pow (g : W) (n : ℕ) : deg (g ^ n) = n * deg g := by
  simpa using congrArg Multiplicative.toAdd (map_pow (degHom W) g n)

@[simp] theorem deg_zpow (g : W) (n : ℤ) : deg (g ^ n) = n * deg g := by
  simpa using congrArg Multiplicative.toAdd (map_zpow (degHom W) g n)

variable (W)

/-- Inertia subgroup. -/
def inertia : Subgroup W := (degHom W).ker

instance : (inertia W).Normal := MonoidHom.normal_ker _

@[simp] theorem mem_inertia {g : W} : g ∈ inertia W ↔ deg g = 0 := Iff.rfl

theorem isOpen_inertia : IsOpen (inertia W : Set W) :=
  (isOpen_discrete {0}).preimage continuous_deg

instance : CompactSpace (inertia W) := isCompact_iff_compactSpace.mp compact_ker

/-- The character `q ^ deg g`. -/
def normChar (k : Type*) [Field k] [CharZero k] : W →* k where
  toFun g := (q W : k) ^ deg g
  map_one' := by simp
  map_mul' g h := by rw [deg_mul, zpow_add₀ (cast_q_ne_zero W)]

@[simp] theorem normChar_apply (k : Type*) [Field k] [CharZero k] (g : W) :
    normChar W k g = (q W : k) ^ deg g := rfl

variable {W} {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W']

/-- Compatibility of a homomorphism with Weil degree (as for an extension
of residue degree `d`). -/
structure Compatible (f : W →* W') : Prop where
  continuous : Continuous f
  exists_d : ∃ d : ℕ, q W = q W' ^ d ∧ ∀ g, deg (f g) = d * deg g

namespace Compatible

variable {f : W →* W'} (hf : Compatible f)

/-- Residue degree. -/
def d : ℕ := hf.exists_d.choose

theorem q_eq : q W = q W' ^ hf.d := hf.exists_d.choose_spec.1

theorem deg_eq (g : W) : deg (f g) = hf.d * deg g := hf.exists_d.choose_spec.2 g

theorem d_pos : 0 < hf.d := by
  by_contra! h
  have hq := hf.q_eq
  rw [Nat.eq_zero_of_le_zero h, pow_zero] at hq
  exact one_lt_q.ne' hq

include hf in
theorem deg_pos (g : W) : 0 < deg (f g) ↔ 0 < deg g := by
  rw [hf.deg_eq, mul_pos_iff_of_pos_left (Int.natCast_pos.mpr hf.d_pos)]

include hf in
theorem inertia_iff {g : W} : f g ∈ inertia W' ↔ g ∈ inertia W := by
  rw [mem_inertia, mem_inertia, hf.deg_eq]
  simp [hf.d_pos.ne']

include hf in
theorem q_zpow_deg (k : Type*) [Field k] (g : W) :
    (q W' : k) ^ deg (f g) = (q W : k) ^ deg g := by
  rw [hf.deg_eq, zpow_mul, zpow_natCast, hf.q_eq, Nat.cast_pow]

theorem id : Compatible (MonoidHom.id W) :=
  ⟨continuous_id, 1, (pow_one _).symm, by simp⟩

theorem comp {W'' : Type*} [Group W''] [TopologicalSpace W''] [WeilDegree W'']
    {g : W' →* W''} (hg : Compatible g) (hf : Compatible f) :
    Compatible (g.comp f) := by
  refine ⟨hg.continuous.comp hf.continuous, hg.d * hf.d, ?_, ?_⟩
  · rw [pow_mul, ← hg.q_eq, ← hf.q_eq]
  · intro x
    rw [MonoidHom.comp_apply, hg.deg_eq, hf.deg_eq, Nat.cast_mul, mul_assoc]

end Compatible

end WeilDegree

end OAI.NumberTheory.Langlands
