module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall

/-!
# Seating a concert, with rays chosen separately by aisle point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open Plinth Station
open scoped Classical Finset

variable {k : ℕ} {N : Plinth r.v k} {a : Badge} {A : Badges} {v : Viewport U}
  {z : S.clock.Osc → ℝ} {h : Hall N v z}

abbrev Room (h : Hall N v z) := ∀ i, h.Crowd i

def House (T : h.Room) (a : Badge) :=
  ∃ c > 0, ∀ᶠ i in U.f,
    (∃ b, (T i).localSet = h.aisle a i b) ∧
    ∀ x ∈ (T i).localSet, ∀ j, #((T i).teeth x j) ≤ teeth r a c i j

private lemma seats_card {i} {T : h.Crowd i} {c} {Y : Finset (h.Arch i)}
    (small : ∀ x ∈ Y, ∀ j, #(T.teeth x j) ≤ teeth r a c i j) :
    (#(T.trim Y).seats : ℝ) ≤ #Y * crowd r a c i := by
  have eq := @Trellis.sum _ _ _ (T.trim Y) (fun x j => #(T.teeth x j)) (fun _ _ _ => rfl)
    (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at eq
  rw [eq]
  apply le_trans (Finset.sum_le_sum (g := fun _ => crowd r a c i) ?_)
  · simp [Trellis.trim]
  · intro x hx
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      fun j _ => Nat.cast_le.mpr (small x hx j)

private lemma shed {T : h.Room} (s : House T a) :
    ∃ (b : ∀ i, h.Branch a i), ∃ c > 0, ∀ᶠ i in U.f,
      (#(T i).seats : ℝ) ≤ #(h.aisle a i (b i)) * crowd r a c i ∧
      (#{x ∈ (T i).seats | ¬ h.openSeat i x} : ℝ) ≤ #(h.vacant a i (b i)) * crowd r a c i := by
  obtain ⟨c, hc, g⟩ := s
  let b (i) : h.Branch a i := @Classical.epsilon _ (h.branch_ne a i)
    fun b => (T i).localSet = h.aisle a i b
  refine ⟨b, c, hc, g.mono fun i ⟨p, q⟩ => ?_⟩
  have e : (T i).localSet = h.aisle a i (b i) := Classical.epsilon_spec p
  constructor
  · rw [← e]
    exact seats_card q
  · apply le_trans _ (seats_card (T := T i) ?_)
    · refine Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_)
      rw [Finset.mem_filter, Trellis.mem_seats, e] at hx
      exact Trellis.mem_seats.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx.1.1).2, hx.2⟩, hx.1.2⟩
    · rw [e] at q
      exact fun x hx => q x (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)

variable (w : Tempo r U N A a) (ha : a ∈ h.actors.atSlot k)
include w ha

omit ha in
private lemma volume {c} (hc : 0 ≤ c) {d : I → ℝ} {m : ℝ}
    (hd : Tendsto (fun i => d i * r.sideMass i a) U.f (𝓝 m))
    {u : I → ℝ} {q} (g : Tendsto (fun i => u i / stake r a i) U.f (𝓝 q)) :
    Tendsto (fun i => d i * crowd r a c i * u i) U.f
      (𝓝 (m * c ^ Fintype.card S.clock.Osc * q)) := by
  refine ((hd.mul (w.crowd_limit hc)).mul g).congr fun i => ?_
  field_simp [(r.sideMass_pos i a).ne', (w.stake_pos i).ne']

lemma House.small {T : h.Room} (s : House T a)
    {u : I → ℝ} (up : ∀ i, 0 ≤ u i) {q}
    (g : Tendsto (fun i => u i / stake r a i) U.f (𝓝 q)) :
    ∃ d, ∀ᶠ i in U.f, #(T i).seats * u i ≤ d := by
  obtain ⟨b, c, hc, e⟩ := shed s
  obtain ⟨d, h⟩ := (volume w hc.le (h.roomy ha b) g).isBoundedUnder_le
  refine ⟨d, ?_⟩
  filter_upwards [e, h] with i ei hi
  exact (mul_le_mul_of_nonneg_right ei.1 (up i)).trans hi

lemma House.loss {T : h.Room} (s : House T a)
    {u : I → ℝ} (up : ∀ i, 0 ≤ u i) {q}
    (g : Tendsto (fun i => u i / stake r a i) U.f (𝓝 q)) :
    Tendsto (fun i => #{x ∈ (T i).seats | ¬ h.openSeat i x} * u i) U.f (𝓝 0) := by
  obtain ⟨b, c, hc, e⟩ := shed s
  have t := volume w hc.le (h.missed ha b) g
  rw [zero_mul, zero_mul] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (up i))
    (e.mono fun i hi => mul_le_mul_of_nonneg_right hi.2 (up i))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall
