module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet

/-!
# Anchor tiers and their incidence sides

MS 153–171, `tag:native`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open Filter

/-- `facing` chooses an anchor chart for each slot.
`joint` admits finite unions from different choices.
`double` anchors on both sides simultaneously. -/
inductive Bank where
  | facing (side : ℕ → Bool)
  | joint
  | double

namespace Bank

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type}

abbrev sideCount (b : Bank) (z : ℕ) (t : Bool → Prop) : Prop :=
  match b with
  | .facing s => t (s z)
  | .joint => ∃ i, t i
  | .double => ∀ i, t i

variable (b : Bank) (r : Station I l y) (a : Badges)

/-- Tier at positive depth `(n+1)⁻¹`. -/
def tier (n : ℕ) : Set (Σ i : I, r.poses a i) :=
  {x | r.Allows a n x.1 x.2 ∧ ∀ z : a.slots, b.sideCount z fun i =>
    ((x.2.pair z).string i).Anchored ((n:ℝ)+1)⁻¹ n}

lemma tier_mono : Monotone (b.tier r a) := by
  intro n m le x hx
  refine ⟨hx.1.mono le, fun z => ?_⟩
  have aux : ((m:ℝ)+1)⁻¹ ≤ ((n:ℝ)+1)⁻¹ := by gcongr
  cases b with
  | facing => exact Tags.String.Anchored.mono (hx.2 z) aux le
  | joint =>
      obtain ⟨i,hi⟩ := hx.2 z
      exact ⟨i, hi.mono aux le⟩
  | double => exact fun i => (hx.2 z i).mono aux le

variable (U : UFrame I)

def domain : Set (U.Sky (r.poses a)) := ⋃ n, U.sees (b.tier r a n)

lemma isOpen : IsOpen (b.domain r a U) := isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma domain_double : double.domain r a U = r.Home U a := rfl

lemma domain_facing (s) : (facing s).domain r a U = r.Inlet U a s := rfl

lemma home : r.Home U a ⊆ b.domain r a U := by
  refine Set.iUnion_mono fun _ => U.sees_mono fun x hx => ⟨hx.1,fun z => ?_⟩
  cases b with
  | facing => exact hx.2 z _
  | joint => exact ⟨false,hx.2 z _⟩
  | double => exact hx.2 z

lemma abroad : b.domain r a U ⊆ r.Abroad U a :=
  Set.iUnion_mono fun _ => U.sees_mono fun _ hx => hx.1

lemma subset_inlets : b.domain r a U ⊆ ⋃ s, r.Inlet U a s := by
  classical
  cases b with
  | facing s => exact Set.subset_iUnion (fun s => r.Inlet U a s) s
  | double =>
      exact Set.subset_iUnion_of_subset (fun _ => false) (r.home_subset_inlet ..)
  | joint =>
      rintro x h
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      change ∀ᶠ y in x.f, y ∈ joint.tier r a n at hn
      let P (y : Σ i, r.poses a i) (z : a.slots) (i) :=
        ((y.2.pair z).string i).Anchored ((n:ℝ)+1)⁻¹ n
      have each (z) : ∃ i, ∀ᶠ y in x.f, P y z i := by
        have both : ∀ᶠ y in x.f, P y z false ∨ P y z true := by
          filter_upwards [hn] with y hy
          obtain ⟨i,hi⟩ := hy.2 z
          cases i
          · left; exact hi
          · right; exact hi
        rcases Ultrafilter.eventually_or.mp both with q|q <;> exact ⟨_,q⟩
      choose t ht using each
      let s z := if h : z ∈ a.slots then t ⟨z,h⟩ else false
      refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩
      change ∀ᶠ y in x.f, _ ∧ ∀ z : a.slots, P y z (s z)
      filter_upwards [hn, eventually_all.mpr ht] with y hy h
      exact ⟨hy.1,fun z => by simpa [s, z.property] using h z⟩

end Bank

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
