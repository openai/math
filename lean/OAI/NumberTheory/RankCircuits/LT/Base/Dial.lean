module
public import OAI.NumberTheory.RankCircuits.LT.Base.Fixed
public import OAI.NumberTheory.RankCircuits.LT.Base.Product

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

lemma Ade.base_mapU_dial (f : K →+* L) (s : ℝ) : mapU f (dial K s) = dial L s := by
  refine Units.ext (ext fun q => ?_)
  cases q with
  | none =>
    simp [dial,mapU,postU]
    ext
    simp
  | some p =>
    have h : (some p : Row) ≠ none := by simp
    simp [dial,mapU,postU,post_apply_of_ne h]

lemma Ade.base_dial_pow (K : Type) [Field K] [NumberField K] (s : ℝ) (n : ℕ) :
    dial K s ^ n = dial K (n*s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, dial_add]

namespace Flight
variable (t : Flight K L)

lemma NAU_map (x : (Ade K)ˣ) : t.NAU (Ade.mapU t.i x) = x ^ t.d :=
  Units.ext (by rw [Units.val_pow_eq_pow_val]; exact t.NA_i x.val)

lemma NAU_dial (s : ℝ) : t.NAU (Ade.dial L s) = Ade.dial K (t.d*s) := by
  rw [← Ade.base_mapU_dial t.i, t.NAU_map, Ade.base_dial_pow]
