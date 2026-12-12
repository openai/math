module

public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Relative places, orders, local norms -/

@[expose] public section
noncomputable section

open NumberField Function Filter

namespace OAI.NumberTheory.Transcendence.Arith


variable {F K L M : Type*} [Field F] [NumberField F]
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

instance [Algebra K L] : MulAction Gal(L/K) (Place L) where
  smul g := comap (g.symm : L →+* L)
  one_smul := comap_id
  mul_smul g k w := comap_comp w (k.symm : L →+* L) (g.symm : L →+* L)

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : Place L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

end Place

namespace FinPlace

instance [Algebra K L] : MulAction Gal(L/K) (FinPlace L) where
  smul g := comap (g.symm : L →+* L)
  one_smul v := Place.fin.inj (one_smul Gal(L/K) (Place.fin v))
  mul_smul g k v := Place.fin.inj (mul_smul g k (Place.fin v))

omit [NumberField K] in
lemma smul_def [Algebra K L] (g : Gal(L/K)) (w : FinPlace L) :
    g • w = w.comap (g.symm : L →+* L) := rfl

def relE (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.ramificationIdx (𝓞 K)

def relF (i : K →+* L) (w : FinPlace L) : ℕ :=
  letI := i.toAlgebra
  w.asIdeal.inertiaDeg (𝓞 K)

end FinPlace

namespace Place

def relDeg (i : K →+* L) (w : Place L) : ℕ := w.deg / (w.comap i).deg

/-- Multiplicative group embedding into the completion. -/
def algebraUnits (v : Place K) : Kˣ →* v.Completionˣ :=
  Units.map (algebraMap _ _).toMonoidHom

@[simp] lemma coe_algebraUnits (v : Place K) (x : Kˣ) :
    (v.algebraUnits x : v.Completion) = algebraMap K v.Completion x := rfl

variable {i : K →+* L} {v : Place K} {w : Place L}

/-- Completion map on units. -/
def mapUnits (h : w.comap i = v) : v.Completionˣ →* w.Completionˣ :=
  Units.map (map i h).toMonoidHom

/-- Local field norm on units. -/
def normMap (h : w.comap i = v) : w.Completionˣ →* v.Completionˣ :=
  letI := mapAlgebra i h
  Units.map (Algebra.norm v.Completion)

end Place

namespace FinPlace
open Place
variable (v : FinPlace K)

/-- Normalized discrete valuation (positive for small elements). -/
def ord (x : (fin v).Completionˣ) : ℤ := - (v.norm_eq_step x.ne_zero).choose

lemma norm_eq (x : (fin v).Completionˣ) : ‖(x : (fin v).Completion)‖ = v.step ^ (-v.ord x) :=
  neg_neg (v.norm_eq_step x.ne_zero).choose ▸ (v.norm_eq_step x.ne_zero).choose_spec

lemma ord_eq_iff (x : (fin v).Completionˣ) (n : ℤ) :
    v.ord x = n ↔ ‖(x : (fin v).Completion)‖ = v.step ^ (-n) := by
  rw [norm_eq, (zpow_right_strictMono₀ v.one_lt_step).injective.eq_iff, neg_inj]

@[simp] lemma ord_one : v.ord 1 = 0 := by simp [ord_eq_iff]

@[simp] lemma ord_mul (x y : (fin v).Completionˣ) : v.ord (x * y) = v.ord x + v.ord y := by
  rw [ord_eq_iff, Units.val_mul, norm_mul, norm_eq, norm_eq,
    ← zpow_add₀ v.step_pos.ne', neg_add]

def ordHom : (fin v).Completionˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (v.ord x)
  map_one' := v.ord_one
  map_mul' := v.ord_mul

lemma ord_surjective : Surjective v.ord := by
  intro n
  obtain ⟨a, ha⟩ := v.exists_norm_eq_step_zpow (-n)
  have ha0 : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zpow_pos v.step_pos _)
  exact ⟨Units.mk0 a ha0, (v.ord_eq_iff ..).mpr ha⟩

def uniformizer : (fin v).Completionˣ := (v.ord_surjective 1).choose

@[simp] lemma ord_uniformizer : v.ord v.uniformizer = 1 := (v.ord_surjective 1).choose_spec

end FinPlace
end OAI.NumberTheory.Transcendence.Arith
