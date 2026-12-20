module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Routes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

/-- Standard compact subgroup at finite spots; trivial at infinity. -/
def Spot.ballG (v : Spot K r) : Subgroup (GL2 v.F) :=
  if r.isNone then ⊥ else GL.integral v.int

def B.ballG (K : Type) [Field K] [NumberField K] (r : Row) : Subgroup (GL2 (B K r)) :=
  if r.isNone then ⊥ else GL.integral (B.int K r)

abbrev Place.ballG (v : Place K) := v.spot.ballG

namespace Spot

@[simp] lemma ballG_none (v : Spot K none) : v.ballG = ⊥ := by simp [ballG]

lemma ballG_some (v : Spot K (some p)) : v.ballG = GL.integral v.int := by simp [ballG]

lemma ballG_compact (v : Spot K r) : IsCompact (v.ballG : Set (GL2 v.F)) := by
  cases r
  · simp
  rw [ballG_some]; exact GL.compact_integral v.int_compact

lemma ballG_open (v : Spot K (some p)) : IsOpen (v.ballG : Set (GL2 v.F)) := by
  rw [ballG_some]; exact GL.open_integral v.int_open

variable {v : Spot K (some p)}

lemma mem_ballG {x : GL2 v.F} :
    x ∈ v.ballG ↔ ‖x.a‖ ≤ 1 ∧ ‖x.b‖ ≤ 1 ∧ ‖x.c‖ ≤ 1 ∧ ‖x.d‖ ≤ 1 ∧ ‖(det x : v.F)‖ = 1 := by
  rw [ballG_some]
  have eqn : ‖GL.invdet x‖ ≤ 1 ↔ 1 ≤ ‖(det x : v.F)‖ := by
    rw [GL.invdet_eq, Units.val_inv_eq_inv_val, norm_inv,
      inv_le_one₀ (norm_pos_iff.mpr (det x).ne_zero)]
  constructor
  · intro h
    have d := GL.det_mem h
    simp only [GL.mem_integral, mem_int, eqn] at *
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,d.antisymm h.2.2.2.2⟩
  · simp only [GL.mem_integral, mem_int, eqn]
    exact fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e.ge⟩

lemma upper_mem_ballG {z : v.F} : upper z ∈ v.ballG ↔ ‖z‖ ≤ 1 := by simp [ballG_some]
lemma lower_mem_ballG {z : v.F} : lower z ∈ v.ballG ↔ ‖z‖ ≤ 1 := by simp [ballG_some]
lemma turn_mem_ballG (v : Spot K (some p)) : turn ∈ v.ballG := by simp [ballG_some]

lemma diagA_mem_ballG {z : v.Fˣ} : diagA z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_ballG, and_iff_right_of_imp]
  exact le_of_eq

lemma diagD_mem_ballG {z : v.Fˣ} : diagD z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  simp [mem_ballG, and_iff_right_of_imp]
  exact le_of_eq

lemma scalar_mem_ballG {z : v.Fˣ} : scalar z ∈ v.ballG ↔ ‖(z : v.F)‖ = 1 := by
  constructor
  · intro h
    have e := (mem_ballG.mp h).2.2.2.2
    simp at e
    rcases e with e|e <;> linarith [norm_nonneg (z : v.F)]
  · intro h; simp [mem_ballG, h]

lemma mapG_ballG {u : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = u)
    {x : GL2 u.F} : mapG f h x ∈ w.ballG ↔ x ∈ u.ballG := by
  cases r
  · simp only [ballG_none, Subgroup.mem_bot]
    exact map_eq_one_iff _ (GL2.map_injective _ (Spot.map f h).injective)
  · simp [ballG_some, GL.mem_integral]

end Spot

lemma Place.ballG_compact (v : Place K) : IsCompact (v.ballG : Set (GL2 v.F)) :=
  v.spot.ballG_compact

lemma Place.ballG_open (v : Place K) (h : v.row ≠ none) : IsOpen (v.ballG : Set (GL2 v.F)) := by
  rcases v with ⟨_|p,v⟩
  · exact (h rfl).elim
  exact v.ballG_open

namespace B

@[simp] lemma ballG_none : ballG K none = ⊥ := by simp [ballG]

lemma ballG_some : ballG K (some p) = GL.integral (int K (some p)) := by simp [ballG]

lemma ballG_compact : IsCompact (ballG K r : Set (GL2 (B K r))) := by
  cases r
  · simp
  rw [ballG_some]; exact GL.compact_integral int_compact

lemma ballG_open : IsOpen (ballG K (some p) : Set (GL2 (B K (some p)))) := by
  rw [ballG_some]; exact GL.open_integral int_open

lemma mapG_ballG (f : K →+* L) {x : GL2 (B K r)} :
    mapG r f x ∈ ballG L r ↔ x ∈ ballG K r := by
  cases r
  · simp only [ballG_none, Subgroup.mem_bot]
    exact map_eq_one_iff _ (GL2.map_injective _ (map_isometry _ f).injective)
  · simp only [ballG_some, GL.mem_integral, GL.invdet_map, map_a, map_b, map_c, map_d, map_int]

lemma ballG_iff {x : GL2 (B K r)} :
    x ∈ ballG K r ↔ ∀ v : Spot K r, v.readG x ∈ v.ballG := by
  cases r
  · simp only [ballG_none, Spot.ballG_none, Subgroup.mem_bot]
    exact ⟨by rintro rfl; simp, fun h => ext_readG (by simp [h])⟩
  simp only [ballG_some, Spot.ballG_some, GL.mem_integral, GL.invdet_map, map_a, map_b,
    map_c, map_d, int_iff, forall_and]

end B

end OAI.NumberTheory.RankCircuits.LT
