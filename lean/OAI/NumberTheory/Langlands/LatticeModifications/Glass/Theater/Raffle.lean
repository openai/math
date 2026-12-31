module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Odds
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Usher
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cashier

/-!
# Raffle of seats by slow-side request
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal
variable {v : Viewport U} {d : Day Z (Ax S)} {N : Stand r.v Z}
  {h : Theater N v} {c : Cast Z}

variable {o : h.Staff} {W : Directory o d} {q : Hunt Z}

/-- The number of independently usable disjoint subtrellises. -/
def odds (h : Theater N v) (d : Day Z (Ax S)) (c : Cast Z) (q : Hunt Z) (i) :=
  ∏ k, (h.hall k).odds d (c.lead k) (d.right.ratio (q.s k)) i

def Slower (h : Theater N v) (c : Cast Z) :=
  ∀ k, c.lead k ≠ (h.hall k).lead

set_option backward.isDefEq.respectTransparency.types false in
lemma odds_limit (ld : h.Admits h.leads) (ad : h.Admits c)
    (vary : h.Slower c) (d : Day Z (Ax S)) (q : Hunt Z) :
    Tendsto (fun i => h.odds d c q i * h.portion d.right c i *
          Singer.weight (Fintype.card (Ax S)) q.s) U.f (𝓝 1) := by
  simpa [odds, portion, Singer.weight, Finset.prod_mul_distrib] using
    tendsto_finsetProd Finset.univ (fun k _ =>
      Hall.odds_limit (ld k) (ad k) (vary k) d.right (q.pos k))

abbrev Room (h : Theater N v) (i) := ∀ k, (h.hall k).Crowd i

def Room.seats {i} (u : h.Room i) := Fintype.piFinset fun k => (u k).seats

structure Winning (W : Directory o d) (c : Cast Z) (q : Hunt Z)
    (i) (price : h.Seat i → ℝ) (u : h.Room i) : Prop where
  seats : u.seats ⊆ W.seats i
  books (k) : (u k).Books ((h.hall k).branch (c.lead k) i)
  count (k) : (u k).Counts fun _ => teeth r (c.lead k) (d.right.ratio (q.s k)) i
  cheap : h.odds d c q i * ∑ x ∈ u.seats, price x ≤ ∑ x ∈ W.seats i, price x

lemma raffle (W : Directory o d) (ad : h.Admits c) (vary : h.Slower c)
    (q : Hunt Z) (price : ∀ i, h.Seat i → ℝ) (hp : ∀ i x, 0 ≤ price i x) :
    ∃ u : ∀ i, h.Room i, ∀ᶠ i in U.f, Winning W c q i (price i) (u i) := by
  have ne (i) : Nonempty (h.Room i) := ⟨fun k => (W.book k).seats i⟩
  rw [← U.eventually_exists]
  have pos k := d.right.ratio_pos (q.pos k)
  filter_upwards [eventually_all.mpr (fun k =>
    Hall.blocks_pos (W.lead k) (ad k) (vary k) (pos k) d)] with i hi
  have branch (k) := (h.hall k).branch_ne (c.lead k) i
  obtain ⟨u, hu, cheap⟩ := Trellis.lots
    (m := fun k _ => teeth r (c.lead k) (d.right.ratio (q.s k)) i)
    (fun k => (h.hall k).branch (c.lead k) i)
    (fun k => (W.book k).all i) (fun k => (W.book k).count i) hi
    (fun k _ => Hall.fits (ad k) (pos k) d i)
    (fun x _ => hp i x)
  simp only [Hall.options_card] at cheap
  refine ⟨u, ?_, fun k => (hu k).1.1, fun k => (hu k).1.2, cheap⟩
  exact fun _ hx => Fintype.mem_piFinset.mpr
    fun k => (hu k).2 (Fintype.mem_piFinset.mp hx k)

def Directory.lucky (W : Directory o d) {i} (u : h.Room i) : Finset (W.roll.L i) :=
  Finset.univ.filter (fun x => W.seat i x ∈ u.seats)

lemma lucky_image (W : Directory o d) {i} (u : h.Room i) (hu : u.seats ⊆ W.seats i) :
    (W.lucky u).image (W.seat i) = u.seats := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨_, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  · exact fun hx => ⟨⟨x, hu hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

def Directory.price (W : Directory o d) (cost : ∀ i, W.roll.L i → ℝ)
    (i) (x : h.Seat i) :=
  if hx : x ∈ W.seats i then cost i ⟨x, hx⟩ else 0

set_option backward.isDefEq.respectTransparency.types false in
lemma Winning.accept {cost : ∀ i, W.roll.L i → ℝ} {i} {u : h.Room i}
    (win : Winning W c q i (W.price cost i) u) :
    h.odds d c q i * ∑ x ∈ W.lucky u, cost i x ≤ ∑ x, cost i x := by
  have eq (x) : W.price cost i (W.seat i x) = cost i x := dite_eq_left x.2
  have inj : Function.Injective (W.seat i) := fun _ _ => Subtype.ext
  have cheap := win.cheap
  rw [← lucky_image W u win.seats, Finset.sum_image inj.injOn,
    ← Finset.sum_attach (W.seats i)] at cheap
  simp_rw [eq] at cheap
  exact cheap

structure Lucky (W : Directory o d) (c : Cast Z) (q : Hunt Z)
    (cost : ∀ i, W.roll.L i → ℝ) where
  probe : q ∈ d.Q.hunts
  room (i) : h.Room i
  win : ∀ᶠ i in U.f, Winning W c q i (W.price cost i) (room i)

lemma lucky (W : Directory o d) (ad : h.Admits c) (vary : h.Slower c)
    (probe : q ∈ d.Q.hunts) (cost : ∀ i, W.roll.L i → ℝ)
    (hc : ∀ i x, 0 ≤ cost i x) :
    Nonempty (Lucky W c q cost) := by
  have hp : ∀ i x, 0 ≤ W.price cost i x := by
    intro i x
    unfold Directory.price
    split
    · exact hc ..
    · exact le_rfl
  obtain ⟨room, win⟩ := raffle W ad vary q _ hp
  exact ⟨probe, room, win⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater
