module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Tableau
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cover

/-!
# Detection of graph classes

An invisible Cartier class which also reads zero on all graph
rectangles must vanish. This is where we pass from global residue
reads to a finite page (working uniformly over all sails) and
then algebraize.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

open Filter

variable [FiberAPI]

/-- Graph space. -/
abbrev glacier (p q : Primes) := Glacier.ice q (asleep p q) (cart p q)

lemma graph_channel (pq : p ≠ q) {r t : Seat q} (kr : r.OverKnot) (kt : t.OverKnot) :
    Glacier.Channel q (glacier p q) (stripe r t) :=
  channel pq kr kt fun _ h =>
    Tableau.exists_color pq kr kt (Cart.hush h.1 r) (Cart.hush h.1 t) (Asleep.every h.2)

namespace Page

lemma Point.seat_le {A : Page q} (x : A.Point) : x.m ≤ x.seat.dust := by
  have h := x.seat.dust_le A
  rwa [x.lands] at h

omit [FiberAPI] in
lemma deep (q) (d) : ∀ᶠ A : Page q in atTop, d ≤ A.n :=
  (eventually_ge_atTop (first q d)).mono fun _ => mono_n

lemma spins (q) (f : X) : (Set.range fun g : Reel q => helm g • f).Finite :=
  let ⟨A,h⟩ := cover q f
  ((A.rollsF (plinth q)).orbit h).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,helm_mem g,rfl⟩)

lemma vertical_tint (pq : p ≠ q) (ne : n ≠ 0) (r : Rep n w f)
    (h : w ∈ Glacier.invisible q (asleep p q)) :
    ∀ᶠ A : Page q in atTop, ∀ i : A.Panel, ∃ b ∈ A.F, Tint i.dust f (b^n) := by
  have u : ∀ᶠ A : Page q in atTop, ∀ x ∈ Set.range (fun g : Reel q => helm g • f),
      ∃ b ∈ A.F, Tint (mast q).dust x (b^n) := by
    apply (eventually_all_finite (spins q f)).mpr
    rintro _ ⟨g,rfl⟩
    have k := h _ (Reel.det g)
    rw [← helm_cv] at k
    obtain ⟨b,t⟩ := (mast q).fine.hushed pq k ne (r.smul _)
    exact (eventual q b).mono fun _ m => ⟨_,m,t⟩
  filter_upwards [u,eventual q f] with A k hf
  intro i
  obtain ⟨g,e⟩ := whirl_cover i.sail
  obtain ⟨_,m,t⟩ := k (helm g⁻¹ • f) ⟨g⁻¹,rfl⟩
  have t := t.move ((mast q).dust_move (helm_harbor g))
  unfold whirl at e
  rw [e,map_inv,smul_inv_smul,smul_pow'] at t
  have l := A.staysF _ (helm_mem g) m
  exact ⟨_,l,Tint.make i.fine.ring (i.tick.vanishes.mpr
    ⟨by silk [A.safe],i.sail.mem_dust.mp (t.read i.sail.center_ring)⟩)⟩

end Page

/-- Reads zero on graph. -/
def Flat (q : Primes) (w : V p) : Prop :=
  ∀ r t : Seat q, r.OverKnot → t.OverKnot → ∀ x y, stripe r t w x y = 0

namespace Flat

variable {A : Page q} (pq : p ≠ q)
variable (h : Flat q w) (o : Octave p n) (r : Rep n w f)
include pq h o r

lemma align {x y : A.Point} (k : x.Knot) {a} (ta : Tint x.m f (a^n))
    (b : A.Panel → X) (m : ∀ i : A.Panel, b i ∈ A.F) (t : ∀ i : A.Panel, Tint i.dust f (b i ^ n))
    (e : ∀ i : A.Panel, Tint (x.m + i.dust) (b i) a)
    {d} (md : d ∈ A.F) (td : Tint y.m f (d^n)) :
    ∃ g ∈ A.F, Tint y.m f (g^n) ∧ ∀ i : A.Panel, y.R ≤ i.W → Tint (y.m + i.dust) (b i) g := by
  have cool := o.cool pq
  obtain ⟨s,u⟩ := y.exists_on
  have l := (y.on_panel s).mp u
  choose c v z using fun (i : A.Panel) (j : y.R ≤ i.W) =>
    (y.edge_fine j).color cool md (m i) td (t i)
  refine ⟨_, A.safe.box.mul_mem md (y.fine.dye_mem cool (v _ l)), td.twist (v _ l), fun i j => ?_⟩
  by_cases ky : y.Knot
  · have inc s := (y.on_panel s).mp (ky.on s)
    have T : Tableau x.seat y.seat w (fun s => c _ (inc s)) := by
      refine ⟨_,o,_,r,_,_,ta.mono x.seat_le,td.mono y.seat_le,fun s => ?_⟩
      exact ⟨v _ (inc s),_,(t _).mono (A.dust_le s),
        (e _).mono (add_le_add x.seat_le (A.dust_le s)),
        (z _ (inc s)).mono (add_le_add y.seat_le (A.dust_le s))⟩
    have eq := T.constant pq k.over ky.over (h _ _ k.over ky.over) s i.sail
    rw [eq]
    simpa only [i.back] using z _ (inc i.sail)
  have eq := (Page.Point.trim ky).unique u ((y.on_sail i).mpr j)
  rw [i.back] at eq
  subst i
  exact z _ j

lemma vanishes (depth : A.n ≠ 0) (c : A.Bark n f)
    (t : ∀ i : A.Panel, ∃ b ∈ A.F, Tint i.dust f (b^n)) : w = 0 := by
  have cool := o.cool pq
  obtain ⟨x,k⟩ := A.knot_exists depth
  obtain ⟨_,ma,ta⟩ := c.nice.tint o.pos x
  choose b m z e using fun i =>
    let ⟨_,m,z⟩ := t i
    (x.edge_fine ((x.on_sail i).mp (k.on _))).align cool ma m ta z
  obtain ⟨_,_,eq⟩ := Fabric.recover (A.tamed cool) c.vu b m
    (fun i => (z i).read i.fine.ring)
    (fun y =>
      let ⟨_,md,td⟩ := c.nice.tint o.pos y
      let ⟨_,md,td,u⟩ := h.align pq o r k ta b m z e md td
      ⟨_,md,td.read y.ring, fun i j => (u i j).read (y.edge_fine j).ring⟩)
  exact (r.zero_iff o.ne).mpr ⟨_,eq.symm⟩

end Flat

lemma Flat.zero (pq : p ≠ q) (h : Flat q w) (g : w ∈ glacier p q) : w = 0 := by
  obtain ⟨_,o,_,r,A,c⟩ := Cart.bark g.1
  obtain ⟨_,a,t,z⟩ := ((eventually_ge_atTop A).and
    ((Page.deep q 1).and (Page.vertical_tint pq o.ne r g.2))).exists
  exact h.vanishes pq o r (Nat.ne_of_gt t) (c.up a) z

theorem detection (pq : p ≠ q) (w : V p) (g : w ∈ glacier p q) (nw : w ≠ 0) :
    ∃ D, Glacier.Channel q (glacier p q) D ∧ ∃ x y, D w x y ≠ 0 := by
  by_contra! h
  exact nw (Flat.zero pq (fun _ _ a b => h _ (graph_channel pq a b)) g)

end OAI.NumberTheory.RankCircuits.XL.Fiber
