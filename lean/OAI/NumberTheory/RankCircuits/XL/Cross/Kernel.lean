module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Color
public import OAI.NumberTheory.RankCircuits.XL.Cross.Strict
public import OAI.NumberTheory.RankCircuits.XL.Cross.Totals
public import OAI.NumberTheory.RankCircuits.XL.Auto.Strong
public import OAI.NumberTheory.RankCircuits.XL.Auto.Reps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)

/-- Oriented chord at an adelic argument. -/
structure Chord where
  g : GA
  x : P
  y : P

namespace Chord

def move (δ : QG) (X : Chord) : Chord := ⟨irat δ * X.g, δ • X.x, δ • X.y⟩
def shift (X : Chord) (a : GA) : Chord := ⟨X.g * a, X.x, X.y⟩

theorem reduce (X : Chord) :
    ∃ δ k x y, move δ ⟨ig k, x, y⟩ = X := by
  obtain ⟨δ,k,h⟩ := factor_irat_ig X.g
  exact ⟨δ,k,δ⁻¹ • X.x,δ⁻¹ • X.y,by simp [move,h]⟩

/-- Both endpoints inside the palette. -/
def inside (X : Chord) {p : Primes} (A : Set (Hue p)) : Prop :=
  hue p X.g X.x ∈ A ∧ hue p X.g X.y ∈ A

variable {p : Primes} {A B : Set (Hue p)} {X : Chord}

theorem inside.mono (h : X.inside A) (i : A ⊆ B) : X.inside B :=
  ⟨i h.1, i h.2⟩

@[simp] theorem inside_move (δ : QG) : (X.move δ).inside A ↔ X.inside A := by
  simp [inside, move, hue_map]

theorem inside_shift {a : GA} (ha : a ∈ gray p) : (X.shift a).inside A ↔ X.inside A := by
  simp [inside, shift, hue_shift _ ha]

end Chord

variable (U : Level) (X Y : Chord)

def incidence (γ : QG) : ℤ :=
  tick (Y.g⁻¹ * (irat γ * X.g) ∈ U.ga) * link (γ • X.x) (γ • X.y) Y.x Y.y

def kernel : ℤ := ∑ᶠ γ, incidence U X Y γ

theorem incidence_move_left (δ γ : QG) :
    incidence U (X.move δ) Y γ = incidence U X Y (γ * δ) := by
  simp [incidence, Chord.move, mul_assoc, mul_smul]

theorem incidence_move_right (δ γ : QG) :
    incidence U X (Y.move δ) γ = incidence U X Y (δ⁻¹ * γ) := by
  simp [incidence, Chord.move, mul_assoc, mul_smul]
  rw [← link_map δ⁻¹]
  simp

theorem incidence_sg (k l : KA) (x y a b : P) (γ : SG) :
    incidence U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩ (sgQ γ) =
    tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b := by
  simp only [incidence, irat_sgQ, ← map_inv, ← map_mul, Level.ig_mem_ga]

private theorem totals_compact (k l : KA) (x y a b : P) :
    Totals (incidence U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) ∧
    Totals (fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
      (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) := by
  have hs := Totals.of_finite (f := fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
    ((finite_links ..).subset (fun _ h => right_ne_zero_of_mul h))
  have ht := hs.push sgQ sgQ_injective (fun γ => (incidence_sg U k l x y a b γ).symm) (by
    intro δ h
    obtain ⟨u,_,e⟩ := (tick_ne_zero _).mp (left_ne_zero_of_mul (show _ * _ ≠ 0 from h))
    apply (irat_mem_range_ig δ).mp
    exact ⟨l * u * k⁻¹, by rw [map_mul, map_mul, map_inv, e]; dsimp; group⟩)
  unfold kernel
  rw [ht.eq]
  exact ⟨ht, hs⟩

theorem totals_sg (k l : KA) (x y a b : P) :
    Totals (fun γ =>
      tick (l⁻¹ * (sgK γ * k) ∈ U.ka) * link (sgQ γ • x) (sgQ γ • y) a b)
      (kernel U ⟨ig k,x,y⟩ ⟨ig l,a,b⟩) :=
  (totals_compact ..).2

theorem totals_kernel : Totals (incidence U X Y) (kernel U X Y) := by
  obtain ⟨δ,k,x,y,rfl⟩ := X.reduce
  obtain ⟨ε,l,a,b,rfl⟩ := Y.reduce
  apply Totals.of_finite
  have h := (totals_compact U k l x y a b).1.equiv ((Equiv.mulRight δ).trans (Equiv.mulLeft ε⁻¹))
  exact (h.congr fun γ => ((incidence_move_left ..).trans (incidence_move_right ..)).symm).finite

theorem kernel_swap : kernel U X Y = -kernel U Y X := by
  rw [← add_eq_zero_iff_eq_neg]
  refine ((totals_kernel U X Y).add ((totals_kernel U Y X).equiv (Equiv.inv _))).match_of
    Totals.zero ?_
  intro γ
  rw [add_eq_zero_iff_eq_neg]
  change incidence U X Y γ = - incidence U Y X γ⁻¹
  simp only [incidence, map_inv]
  rw [← Subgroup.inv_mem_iff, link_swap, ← link_map γ⁻¹]
  simp [mul_assoc]

theorem kernel_move_left (δ : QG) : kernel U (X.move δ) Y = kernel U X Y :=
  (totals_kernel ..).match_of ((totals_kernel ..).equiv (Equiv.mulRight δ))
    (incidence_move_left U X Y δ)

theorem kernel_move_right (δ : QG) : kernel U X (Y.move δ) = kernel U X Y := by
  rw [kernel_swap, kernel_move_left, ← kernel_swap]

theorem kernel_shift_left {a : GA} (ha : a ∈ U.ga) :
    kernel U (X.shift a) Y = kernel U X Y :=
  (totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp [incidence, Chord.shift, ← mul_assoc, U.ga.mul_mem_cancel_right ha])

theorem kernel_shift_right {a : GA} (ha : a ∈ U.ga) :
    kernel U X (Y.shift a) = kernel U X Y := by
  rw [kernel_swap, kernel_shift_left _ _ _ ha, ← kernel_swap]

theorem kernel_normal {a : GA} (ha : a ∈ Subgroup.normalizer (U.ga : Set GA)) :
    kernel U (X.shift a) Y = kernel U X (Y.shift a⁻¹) :=
  (totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp only [incidence, Chord.shift, ← mul_assoc, mul_inv_rev, inv_inv]
    rw [Subgroup.mem_normalizer_iff'.mp ha]
    simp only [mul_assoc])

variable {U} {p : Primes} {A : Set (Hue p)}

private theorem not_equal (hu : U.ga ≤ gray p)
    {g h : GA} {γ : QG} (e : h⁻¹ * (irat γ * g) ∈ U.ga)
    {x a : P} (hx : hue p g x ∈ A) (ha : hue p h a ∉ A) :
    γ • x ≠ a := by
  rintro rfl
  apply ha
  rwa [← hue_shift _ (hu e), mul_inv_cancel_left, hue_map]

theorem kernel_chain_left (hu : U.ga ≤ gray p)
    {g : GA} {x y z : P}
    (hx : hue p g x ∈ A) (hy : hue p g y ∈ A) (hz : hue p g z ∈ A)
    (hY : Y.inside Aᶜ) :
    kernel U ⟨g,x,y⟩ Y + kernel U ⟨g,y,z⟩ Y = kernel U ⟨g,x,z⟩ Y := by
  refine ((totals_kernel ..).add (totals_kernel ..)).match_of (totals_kernel ..) ?_
  intro γ
  simp only [incidence, ← mul_add]
  by_cases e : Y.g⁻¹ * (irat γ * g) ∈ U.ga
  · rw [link_chain] <;> exact not_equal hu e (by assumption) (by first | exact hY.1 | exact hY.2)
  · simp [e]

theorem kernel_chain_right (hu : U.ga ≤ gray p)
    {g : GA} {x y z : P}
    (hx : hue p g x ∉ A) (hy : hue p g y ∉ A) (hz : hue p g z ∉ A)
    (hX : X.inside A) :
    kernel U X ⟨g,x,y⟩ + kernel U X ⟨g,y,z⟩ = kernel U X ⟨g,x,z⟩ := by
  rw [kernel_swap, kernel_swap U X, ← neg_add,
    kernel_chain_left X hu (A := Aᶜ) hx hy hz (by simpa using hX), ← kernel_swap]

/-! ## Trace identities -/

variable {ι : Type} [Fintype ι]

/-- Partition of a group by cosets. -/
theorem sum_tick_coset {G : Type} [Group G] {H K : Subgroup G} (le : K ≤ H)
    {a : ι → G} (r : Reps H K a) (x : G) :
    ∑ i, tick ((a i)⁻¹ * x ∈ K) = tick (x ∈ H) := by
  by_cases h : x ∈ H
  · obtain ⟨i,hi⟩ := r.cover x h
    rw [Fintype.sum_eq_single i, tick_of hi, tick_of h]
    intro j ne
    exact tick_not fun hj => ne (r.unique j i
      (QuotientGroup.eq.mp ((QuotientGroup.eq.mpr hj).trans (QuotientGroup.eq.mpr hi).symm)))
  rw [tick_not h]
  exact Finset.sum_eq_zero fun i _ => tick_not fun hi => h
    ((H.mul_mem_cancel_left (H.inv_mem (r.mem i))).mp (le hi))

variable {V : Level} {a : ι → GA}

theorem kernel_trace_right (le : V ≤ U) (r : Reps U.ga V.ga a) :
    ∑ i, kernel V X (Y.shift (a i)) = kernel U X Y :=
  (Totals.sum fun _ => totals_kernel ..).match_of (totals_kernel ..) (by
    intro γ
    simp only [incidence, Chord.shift, mul_inv_rev, mul_assoc, ← Finset.sum_mul,
      sum_tick_coset (Level.ga_mono le) r])

theorem kernel_trace_left (le : V ≤ U) (r : Reps U.ga V.ga a) :
    ∑ i, kernel V (X.shift (a i)) Y = kernel U X Y := by
  simp only [kernel_swap _ _ Y, Finset.sum_neg_distrib, kernel_trace_right _ _ le r]

end OAI.NumberTheory.RankCircuits.XL.Cross
