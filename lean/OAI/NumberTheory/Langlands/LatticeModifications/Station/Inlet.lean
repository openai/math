module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor

/-!
# Shallow and deep anchor variants

`Inlet`: use just **one** side per slot.
`Below`: both sides, fixed positive depth, typically large.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} (r : Station I l y) (U : UFrame I) (A : Badges)

def Inlet (side : ℕ → Bool) : Set (U.Sky (r.poses A)) :=
  ⋃ n, U.sees {x | r.Allows A n x.1 x.2 ∧ ∀ z, ((x.2.pair z).string (side z)).Anchored ((n:ℝ)+1)⁻¹ n}

def Below (d : ℝ) : Set (U.Sky (r.poses A)) :=
  ⋃ n, U.sees {x | r.Allows A n x.1 x.2 ∧ x.2.Anchored d n}

lemma isOpen_inlet (s) : IsOpen (r.Inlet U A s) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma isOpen_below (d) : IsOpen (r.Below U A d) :=
  isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma home_subset_inlet (s) : r.Home U A ⊆ r.Inlet U A s :=
  Set.iUnion_mono fun _ => U.sees_mono fun _ h => ⟨h.1, fun _ => h.2 _ _⟩

lemma inlet_subset_abroad (s) : r.Inlet U A s ⊆ r.Abroad U A :=
  Set.iUnion_mono fun _ => U.sees_mono fun _ h => h.1

lemma below_subset_home {d} (hd : 0 < d) : r.Below U A d ⊆ r.Home U A := by
  apply Set.iUnion_subset
  intro n
  obtain ⟨k,hk⟩ := exists_nat_gt d⁻¹
  refine Set.subset_iUnion_of_subset (n+k) (U.sees_mono fun _ h =>
    ⟨h.1.mono (by omega), h.2.mono ?_ (by omega)⟩)
  rw [inv_le_comm₀ (by positivity) hd, Nat.cast_add]
  exact hk.le.trans (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

lemma below_anti : Antitone (r.Below U A) :=
  fun _ _ he => Set.iUnion_mono fun _ => U.sees_mono fun _ h => ⟨h.1, h.2.mono he le_rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station
