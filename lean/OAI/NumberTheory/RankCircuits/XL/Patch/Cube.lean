module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Passage

/-!
Reversible propagation over a cube of local changes.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Patch

open Nat (Primes)
open Module (End)
open Gal North Iw Auto

noncomputable section
variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
variable {a : Anchor p}
variable {wheel : Kq p →* End ℤ_[p] H} {tr : GQ → End ℤ_[p] H}

variable {S R U : Finset Primes} {thin : Option Primes}
variable {V : Finset Primes → Submodule ℤ_[p] H}
variable {b : Gauges a S}

namespace Cot
variable {q : Primes} {r : LRes p q} {g : Gauge r}

def Step (c d : Cot g) (Y : Lifting r) : Prop :=
  Y.Solid ∧ Y ∈ c.chamber ∧ d.mark Y ≠ 0

def Cross (c d : Cot g) : Prop :=
  ∃ Y, c.Step d Y ∧ Y.St ∧ Y.Ur

def Ready (c : Cot g) : Prop := ∃ Y, c.Step c Y

def Hits (c : Cot g) (Y : Lifting r) : Prop := Y ∈ c.chamber ∧ c.mark Y ≠ 0

structure Low (c : Cot g) (R : Finset Primes) : Prop where
  ready : c.Ready
  select (Y) : (q ∈ R → Y.Ur) → c.mark Y ≠ 0 → Y ∈ c.chamber

/-- Local data for the reversible edge. -/
structure Change (lo hi mid : Cot g) : Prop where
  ready : hi.Ready
  select (Y) : hi.mark Y ≠ 0 → Y ∈ hi.chamber
  thin (Y) : Y.St → mid.mark Y ≠ 0 → Y ∈ mid.chamber
  down : hi.Cross lo
  up : lo.Cross mid
  out : ∃ Y, mid.Step hi Y

end Cot

namespace Via
variable {q : S} {d d' : Bed b}

/-- Fill unrelated primes with points at which their own markers are nonzero. -/
theorem fill {Y} (step : (d q).Step (d' q) Y)
    (off : ∀ r, r ≠ q → d r = d' r ∧ (d r).Ready) :
    ∃ y, Via d d' y ∧ y.here q = Y := by
  have (r : S) : ∃ z, (d r).Step (d' r) z ∧ ∀ h : q = r, z = h ▸ Y := by
    by_cases h : r = q
    · subst r; exact ⟨Y, step, fun _ => rfl⟩
    obtain ⟨e, z, hz⟩ := off r h
    rw [← e]
    exact ⟨z, hz, fun h' => False.elim (h h'.symm)⟩
  choose z hz h using this
  exact ⟨Site.localize z, ⟨Site.localize_solid (fun r => (hz r).1),
    fun r => (hz r).2.1, d'.mark_ne.mpr (fun r => (hz r).2.2)⟩, h q rfl⟩

theorem crossing (step : (d q).Cross (d' q))
    (off : ∀ r, r ≠ q → d r = d' r ∧ (d r).Ready) :
    Crossing q d d' := by
  obtain ⟨_, h, st, ur⟩ := step
  obtain ⟨_, v, rfl⟩ := fill h off
  exact ⟨_, v, st, ur⟩

end Via

structure Cube (lo : Bed b) (R L : Finset Primes) where
  hi : Bed b
  mid : Bed b
  sub : L ⊆ R
  low (q) : (lo q).Low R
  change (q : S) : q.val ∈ L → (lo q).Change (hi q) (mid q)

namespace Cube
variable {lo : Bed b} {L : Finset Primes}
variable (C : Cube lo R L)

def mix (U : Finset Primes) (thin : Option Primes) : Bed b :=
  fun q => if q.val ∈ U then
    (if thin = some q.val then C.mid q else C.hi q) else lo q

theorem safe (hu : U ⊆ L) (ht : ∀ q, thin = some q → q ∈ U) :
    (C.mix U thin).Safe R U thin := by
  refine ⟨hu.trans C.sub, ht, fun Q Z hz ne q => ?_⟩
  have hn := (C.mix U thin).mark_ne.mp ne q
  unfold mix at *
  by_cases h : q.val ∈ U
  · rw [ite_eq_left h] at hn ⊢
    have c := C.change q (hu h)
    by_cases he : thin = some q.val
    · rw [ite_eq_left he] at hn ⊢
      exact c.thin _ (hz.st _ he) hn
    · rw [ite_eq_right he] at hn ⊢
      exact c.select _ hn
  · rw [ite_eq_right h] at hn ⊢
    exact (C.low q).select _ (fun hr => hz.ur _ hr h) hn

theorem ready (hu : U ⊆ L) (q) : (C.mix U none q).Ready := by
  by_cases h : q.val ∈ U
  · simpa [mix, h] using (C.change q (hu h)).ready
  · simpa [mix, h] using (C.low q).ready

variable [Loom] [Gear] (K : Calendar wheel tr V b R)

theorem edge (hu : U ⊆ L) (q : S) (hq : q.val ∈ U) :
    K.Lit U none (C.mix U none) ↔ K.Lit (U.erase q.val) none (C.mix (U.erase q.val) none) := by
  have c := C.change q (hu hq)
  have he := (Finset.erase_subset q.val U).trans hu
  have off (r) (h : r ≠ q) :
      C.mix U none r = C.mix (U.erase q.val) none r ∧
      C.mix U (some q.val) r = C.mix U none r := by
    have hn : r.val ≠ q.val := fun e => h (Subtype.ext e)
    simp [mix, hn, hn.symm]
  rw [show lo q = C.mix (U.erase q.val) none q by simp [mix],
      show C.hi q = C.mix U none q by simp [mix, hq],
      show C.mid q = C.mix U (some q.val) q by simp [mix, hq]] at c
  refine Calendar.Lit.edge K hq (C.safe he (by simp)) (C.safe hu (by simp))
    (C.safe hu (by simpa)) (Via.crossing c.down ?_) (Via.crossing c.up ?_) ?_
  · exact fun r h => ⟨(off r h).1, C.ready hu r⟩
  · exact fun r h => ⟨((off r h).2.trans (off r h).1).symm, C.ready he r⟩
  · obtain ⟨_, step⟩ := c.out
    obtain ⟨_, v, _⟩ := Via.fill step (fun r h => ⟨(off r h).2,
      by rw [(off r h).2]; exact C.ready hu r⟩)
    exact ⟨_, v⟩

/-- All lit statuses on the cube agree. -/
theorem iff_light (hu : U ⊆ L) :
    K.Lit U none (C.mix U none) ↔ K.Lit ∅ none lo := by
  induction U using Finset.induction_on with
  | empty => rw [show C.mix ∅ none = lo by funext; simp [mix]]
  | insert q U h ih =>
    have hq := Finset.mem_insert_self q U
    have hm : q ∈ S := K.zone.sub (C.sub (hu hq))
    have e := C.edge K hu ⟨q, hm⟩ hq
    simp only [Finset.erase_insert h] at e
    exact e.trans (ih ((Finset.subset_insert _ _).trans hu))

end Cube
end
end OAI.NumberTheory.RankCircuits.XL.Patch
