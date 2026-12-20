module
public import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

namespace Spot

variable (v : Spot K r)

@[expose] def intU : Subgroup v.Fˣ := v.int.toSubmonoid.units

variable {v} in
lemma mem_intU {x : v.Fˣ} : x ∈ v.intU ↔ x.val ∈ v.int ∧ x⁻¹.val ∈ v.int :=
  Submonoid.mem_units_iff _ _

@[simp] lemma intU_none (v : Spot K none) : v.intU = ⊤ := by
  ext; simp [mem_intU]

@[simp] lemma intU_iff {v : Spot K (some p)} {x : v.Fˣ} : x ∈ v.intU ↔ ‖x.val‖ = 1 := by
  simp only [mem_intU, mem_int, Units.val_inv_eq_inv_val, norm_inv,
    inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
  exact le_antisymm_iff.symm

lemma intU_open : IsOpen (v.intU : Set v.Fˣ) :=
  (v.int_open.preimage Units.continuous_val).inter
    (v.int_open.preimage (Units.continuous_val.comp continuous_inv))

lemma intU_compact (v : Spot K (some p)) : IsCompact (v.intU : Set v.Fˣ) :=
  Submonoid.units_isCompact v.int_compact

@[simp] lemma map_intU {w : Spot L r} (f : K →+* L) (h : w.under f = v) (x : v.Fˣ) :
    mapU f h x ∈ w.intU ↔ x ∈ v.intU := by
  cases r <;> simp [mapU]
end Spot

abbrev Place.intU (v : Place K) := v.spot.intU

namespace B

@[expose] def intU (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (B K r)ˣ :=
  (int K r).toSubmonoid.units

lemma mem_intU {x : (B K r)ˣ} :
    x ∈ intU K r ↔ x.val ∈ int K r ∧ x⁻¹.val ∈ int K r :=
  Submonoid.mem_units_iff _ _

@[simp] lemma intU_none : intU K none = ⊤ := by
  ext; simp [mem_intU]

lemma intU_open : IsOpen (intU K r : Set (B K r)ˣ) :=
  (int_open.preimage Units.continuous_val).inter
    (int_open.preimage (Units.continuous_val.comp continuous_inv))

lemma intU_compact : IsCompact (intU K (some p) : Set (B K (some p))ˣ) :=
  Submonoid.units_isCompact int_compact

lemma intU_iff {x : (B K r)ˣ} :
    x ∈ intU K r ↔ ∀ v : Spot K r, v.readU x ∈ v.intU := by
  simp only [mem_intU, int_iff, Spot.mem_intU, forall_and]
  rfl

@[simp] lemma map_intU (f : K →+* L) (x : (B K r)ˣ) :
    mapU r f x ∈ intU L r ↔ x ∈ intU K r := by
  rw [mem_intU, mem_intU, ← map_int f (x:=x.val), ← map_int f (x:=x⁻¹.val)]
  rfl

end B

namespace Ade

lemma lateU (x : (Ade K)ˣ) : ∀ᶠ r in cofinite, getU r x ∈ B.intU K r :=
  (x.val.late.and x⁻¹.val.late).mono fun _ h => B.mem_intU.mpr h

lemma lateU_place (x : (Ade K)ˣ) :
    ∀ᶠ v : Place K in cofinite, v.readU x ∈ v.intU :=
  Place.cofinite_iff.mpr ((lateU x).mono fun _ => B.intU_iff.mp)
