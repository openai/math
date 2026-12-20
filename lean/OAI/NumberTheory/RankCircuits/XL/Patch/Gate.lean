module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Cube

/-!
Furnishing the local transitions.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {a : Anchor p} {S : Finset Primes}

namespace Cot
variable {q : Primes} {r : LRes p q} {g : Gauge r}
variable {R : Finset Primes}

/-- Common root of two cubes, chosen using the goal lift Y.
It accepts endpoints with prescribed profile off p and R. -/
structure Gate (lo : Cot g) (R : Finset Primes) (Y : Lifting r) : Prop where
  low : lo.Low R
  hit (Z : Lifting r) (hu : q ∈ R → Z.Ur)
      (he : q ∉ R → q ≠ p → Z.profile = Y.profile) : lo.Hits Z
  change (h : q ∈ R) (Z : Lifting r) (hs : Z.Solid) (hv : Z.Strict) :
    ∃ hi mid, lo.Change hi mid ∧ hi.Hits Z

def plain {c : Set (Lifting r)} (chart : Nonempty (Chart g c)) : Cot g where
  chamber := c
  chartable := chart
  mark _ := 1
  gen := fun _ _ D _ _ => D.one_mem

variable {Y : Lifting r}

theorem open_gate (h : q ∉ R) (chart : Nonempty (Chart g Set.univ)) (hy : Y.Solid) :
    ∃ lo : Cot g, lo.Gate R Y :=
  ⟨plain chart, ⟨⟨Y, hy, Set.mem_univ _, one_ne_zero⟩, fun _ _ _ => Set.mem_univ _⟩,
    fun _ _ _ => ⟨Set.mem_univ _, one_ne_zero⟩, fun hh => False.elim (h hh)⟩

variable (away : g.Away)

include away in
theorem fixed_gate (h : q ∉ R) (hp : q ≠ p) (hr : ¬ r.ScalarI) (hy : Y.Solid) :
    ∃ lo : Cot g, lo.Gate R Y := by
  obtain ⟨f, hf, he⟩ := away.profile_select hy
  exact ⟨⟨_, away.profile hr hy, f, hf⟩,
    ⟨⟨Y, hy, rfl, (he Y).mpr rfl⟩, fun Z _ => (he Z).mp⟩,
    fun Z _ hh => ⟨hh h hp, (he Z).mpr (hh h hp)⟩,
    fun hh => False.elim (h hh)⟩

/-- Marker for the thin level in a raising step.
Only needs to distinguish signs when the spectrum is already special. -/
private theorem thin_marker (g : Gauge r) (s : ℤˣ) :
    ∃ f, g.Generates f ∧ (∀ Z, Z.StSign s → f Z ≠ 0) ∧
      (∀ Z, Z.St → f Z ≠ 0 → Z.StSign s) := by
  refine ⟨fun Z => Z.tr (frob q) + ((s.val : ℤ) : QL p) * ((q.val : QL p) + 1), ?_, ?_, ?_⟩
  · intro ι _ D z h
    have hconst := sample_ink D ((s.val : ℤ_[p]) * ((q.val : ℤ_[p]) + 1))
    simp only [map_mul, map_intCast, map_add, map_natCast, map_one] at hconst
    exact D.add_mem (g.traces_of_slice h _) hconst
  · rintro Z ⟨_, hz⟩
    dsimp only
    rw [hz, ← two_mul, ← Nat.cast_add_one]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr s.ne_zero)
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  · rintro Z ⟨t, ht⟩ ne
    have : t = s ∨ t = -s := by
      rcases Int.units_eq_one_or t with rfl|rfl <;>
        rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rcases this with rfl|rfl
    · exact ht
    · simp [ht.2] at ne

include away in
theorem switch_gate (h : q ∈ R) (hr : r.Ur) (hy : Y.Solid) (hy' : Y.Ur ∨ Y.St) :
    ∃ lo : Cot g, lo.Gate R Y := by
  obtain ⟨G, hG, u⟩ : ∃ G : Lifting r, G.Solid ∧ G.Ur := by
    rcases hy' with u|⟨_, h⟩
    · exact ⟨Y, hy, u⟩
    · obtain ⟨G, hG, _, u⟩ := away.interface hr hy h
      exact ⟨G, hG, u⟩
  refine ⟨plain (away.ur hr), ⟨⟨G, hG, u, one_ne_zero⟩, fun _ hu _ => hu h⟩,
    fun _ hu _ => ⟨hu h, one_ne_zero⟩, ?_⟩
  rintro _ Z hs ⟨⟨s, v⟩, nu⟩
  have chart := away.st hr hs v
  obtain ⟨f, hf, fn, fsel⟩ := away.st_select hr hs v nu
  obtain ⟨W, ws, wv, wu⟩ := away.interface hr hs v
  obtain ⟨t, ht, tn, tsel⟩ := thin_marker g s
  exact ⟨⟨_, chart, f, hf⟩, ⟨_, chart, t, ht⟩,
    ⟨⟨Z, hs, v, fn⟩, fsel, tsel,
      ⟨W, ⟨ws, wv, one_ne_zero⟩, ⟨_, wv⟩, wu⟩,
      ⟨W, ⟨ws, wu, tn W wv⟩, ⟨_, wv⟩, wu⟩,
      Z, hs, v, fn⟩, v, fn⟩

end Cot

variable {R L U : Finset Primes} {b : Gauges a S}

def Bed.Gate (lo : Bed b) (R : Finset Primes) (Y : Packet a) : Prop :=
  ∀ q, (lo q).Gate R (Y.here q.val)

variable {Z Y : Packet a}

/-- Furnish the common (bottom) bed. -/
theorem Zone.gate [Loom] (z : Zone a S R) (goal : Endpt R Y L) (solid : Y.Solid) :
    ∃ b : Gauges a S, ∃ lo : Bed b, lo.Gate R Y := by
  choose b hp ha using fun q : S => Loom.gauges z.prime (a.bar.here q.val)
  have (q : S) : ∃ l : Cot (b q), l.Gate R (Y.here q.val) := by
    have hy := solid.here q.val
    by_cases hqp : q.val = p
    · exact Cot.open_gate (hqp.symm ▸ z.notMem) (hp q hqp) hy
    by_cases hr : q.val ∈ R
    · refine Cot.switch_gate (ha q hqp) hr (z.switch _ hr) hy ?_
      by_cases hl : q.val ∈ L
      · exact Or.inr (goal.st _ hl).1
      · exact Or.inl (goal.ur _ hr hl)
    · exact Cot.fixed_gate (ha q hqp) hr hqp (z.fixed _ q.property hr hqp) hy
  choose lo hlo using this
  exact ⟨b, lo, hlo⟩

/-- Build a cube with top hitting a prescribed endpoint. -/
theorem Bed.Gate.cube {lo : Bed b} (gate : lo.Gate R Y) (z : Endpt R Z U)
    (profiles : ∀ q ∈ S, q ∉ R → q ≠ p → Z.profile q = Y.profile q) :
    ∃ C : Cube lo R U, (C.mix U none).Fits (actual S Z) ∧ (C.mix U none).marker Z ≠ 0 := by
  have (q : S) : ∃ hi mid, (q.val ∈ U → (lo q).Change hi mid) ∧
      (if q.val ∈ U then hi else lo q).Hits (Z.here q.val) := by
    by_cases hu : q.val ∈ U
    · obtain ⟨hi, mid, h, hz⟩ := (gate q).change (z.sub hu) (Z.here q.val)
        ((z.solid ⟨_, hu⟩).here q.val) (z.st _ hu)
      exact ⟨hi, mid, fun _ => h, by simpa only [ite_eq_left hu]⟩
    · exact ⟨lo q, lo q, fun h => False.elim (hu h), by
        rw [ite_eq_right hu]
        exact (gate q).hit _ (fun hr => z.ur _ hr hu) (profiles _ q.property)⟩
  choose hi mid hc hit using this
  let C : Cube lo R U := ⟨hi, mid, z.sub, fun q => (gate q).low, hc⟩
  have hz (q) : (C.mix U none q).Hits (Z.here q.val) := by simpa [Cube.mix, C] using hit q
  exact ⟨C, fun q => (hz q).1, (C.mix U none).mark_ne.mpr (fun q => (hz q).2)⟩

/-- Closure of the finite patching argument. -/
theorem standard [Loom] [Gear] : Standard where
  lift zone _ _ _ spring _ _ _ _ start detect goal solid good profiles := by
    obtain ⟨b, lo, gate⟩ := zone.gate goal solid
    obtain ⟨K⟩ := spring.calendar zone b
    -- Descend to common bed, ascend with goal packet.
    obtain ⟨C, _, hit⟩ := gate.cube start profiles
    have light := (C.iff_light K (Finset.Subset.refl _)).mp
      (K.light start.sub detect hit)
    obtain ⟨D, fit, _⟩ := gate.cube goal (fun _ _ _ _ => rfl)
    have lit := (D.iff_light K (Finset.Subset.refl _)).mpr light
    exact lit.sun (D.safe (Finset.Subset.refl _) (by simp)) solid good fit

end
end OAI.NumberTheory.RankCircuits.XL.Patch
