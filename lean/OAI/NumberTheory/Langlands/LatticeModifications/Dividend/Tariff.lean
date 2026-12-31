module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Dividend
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease
import OAI.NumberTheory.Langlands.LatticeModifications.Ward.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Broker pricing principle

At a patch, one chooses high stage statutes and translates estate
fees there. Full-stage pricing then gives exact Legend valuation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Wall AG Campaign

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {V : Type} [Lattice V] [Ranked V] [Lowers V] [OrderBot V]
  {Z : Finset ℕ} {σ : Type}

namespace Dividend
variable (r : Station I l y) (A : Badges) (P : Surface (U.Sky (r.poses A)) V)
  (L : Legend l y Z σ)

def tint : S.Tints Z :=
  fun j => r.s0.dab r.x ⊤ (A.atSlot j)

def Price : Prop :=
  ∀ {e}, 0 ≤ e → L.O.weak (L.mix (tint r A)) e →
    rk (P.env (r.Home U A) (fun x => limUnder x.f (fun i => e (L.loc i.2)))) =
    r.s0.sigma A * L.O.pay (L.mix (tint r A)) e

variable {r A P L} [WarrantLaw.{0,0}]
  {J : Type} [Fintype J] [DecidableEq J] {Q : Wall.Shape (l.roster J)}
  {B : Bunker Q} {v : Viewport U}

omit [WarrantLaw] in
private lemma bold (rv : r.Valid U A) : S.Bold p y (tint (Z := A.slots) r A) := by
  intro j
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp j.property
  refine ClockData.Bold.sum ⟨b, Badges.mem_atSlot.mpr ⟨hb,he⟩⟩ ?_
  intro i hi
  obtain ⟨hi,e⟩ := Badges.mem_atSlot.mp hi
  rw [← e, show (⊤ : Reserve) i = ⊤ from rfl, WorkerSet.width_top, mul_one]
  exact (ClockData.Bold.ink (rv.strict i hi).1 (rv.strict i hi).2).smul (r.x i).width_pos

omit [WarrantLaw] in
private lemma wage {L : Legend l y A.slots σ} (hh : L.Honest) (r : Station I l y) :
    r.s0.sigma A * L.O.gross (L.mix (tint r A)) = r.s0.wage r.x ⊤ A := by
  rw [hh.gross, Schedule.wage, ← A.slots.prod_attach]
  rfl

lemma tariff (rv : r.Valid U A) (shelf : P.Shelf (r.Home U A) (r.s0.wage r.x ⊤ A))
    {E : B.Estate σ} {D : B.Ledger}
    (s : E.Sound) (paid : D.Paid)
    (mix : S.Tints A.slots →ₗ[ℝ] (σ → ℝ))
    (loc : ∀ {q : Venue l y} {Z'}, q.Pose Z' → B.Site)
    (hh : Legend.Honest (l := l) ⟨E.orchard D, mix, @loc⟩)
    (high : ∀ᶠ i in B.skyfilter,
      ∃ (scene : Wall.Scene Q l.field) (w : Watcher r.v Q) (vw : w.view.Views A.slots)
        (u : Statute (B.M i) scene),
        u.crop = D.crop i ∧ u.depth = B.depth i ∧
        (∀ a, ∀ᶠ j in U.f, ∀ x, B.fee i a (loc x) = u.raw w vw a j x) ∧
        u.Warrant r A v P w vw (E.L i (mix (tint r A)))) :
    Price r A P ⟨E.orchard D, mix, @loc⟩ := by
  intro e n p
  have empty : E.weak (mix (tint r A)) 0 := hh.free (hh.wide (bold rv))
  have := s.neBot
  obtain ⟨i,⟨_,w,vw,u,c,d,g,h⟩,⟨eq,k⟩,_,l⟩ :=
    (high.and ((s.eventually_weak p).and (s.eventually_weak empty))).exists
  rw [s.rep_zero, E.H_zero] at l
  let z := mix (tint r A)
  let o := u.ward r U A w vw (E.L i z)
  have full : o.Full P (r.Home U A) := by
    refine ⟨h.upper (w.home ..), ?_,l⟩
    change P.Shelf _ (r.s0.sigma A * u.crop.gross (E.L i z))
    rw [c, ← s.gross paid]
    rwa [← wage hh] at shelf
  let a := B.rep i e
  rw [← show B.fee i a = e from eq] at n ⊢
  have fee : (fun x : U.Sky (r.poses A) =>
      limUnder x.f (fun j => B.fee i a (loc j.2))) = o.fee a := by
    ext x
    apply congrArg lim
    apply Filter.map_congr
    exact (x.tendsto.eventually (g a)).mono fun _ h => h _
  change rk _ = _ * (E.orchard D).pay z _
  rw [fee]
  change rk (o.tab _ _ _) = _
  rw [full.price ((s.fee_nonneg _).mp n) k,
    show o.C = _ from c, show o.depth = _ from d, s.pay paid]
  rfl

omit [WarrantLaw] in
lemma unary {j} (hs : A.slots = {j})
    {k : Legend.Patch l}
    (price : ∀ L : Legend l y A.slots S.clock.Pigment, k.OpenAt L r.v0 → Price r A P L)
    {q : Province l} (hq : k.OpenAt (q.legend y j) r.v0)
    {e} (n : 0 ≤ e) (p : q.O.weak (r.s0.dab r.x ⊤ A) e) :
    rk (P.env (r.Home U A) (fun x => limUnder x.f (fun i => e (q.loc j i.2)))) =
    r.s0.sigma A * q.O.pay (r.s0.dab r.x ⊤ A) e := by
  have ha : A.atSlot j = A := Finset.filter_true_of_mem (by
    intro b hb
    have : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    rwa [hs] at this)
  have t : (q.legend y j).mix (tint r A) = _ :=
    congrArg (r.s0.dab r.x ⊤) ha
  rw [hs] at price
  rw [← t] at p ⊢
  exact price _ hq n p

end Dividend
end OAI.NumberTheory.Langlands.LatticeModifications
