module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Crossbar
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Radiance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Bond
import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Range

/-! # Seating at a booth -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Lighthouse Peak Rees PIT Ministry Clerk Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
  {R : Roster} {B : Wall.Shape R} {x y : Pod B M}
  {r : PIT.Station I} {Q : Floor r h e} {paint : Worth.Paint S r}
  {i : Sail e x} {k : Sail e y} {a : Bracket x y} {z : x.P.Yaw} {w : y.P.Yaw} {d : Bool}
  {j c : ℚ} {b : Worth.Mask S}

/-- Pose fee readout. -/
abbrev stub (e : Eagle s Ω) (f : e.P.O.Fee) (x : s.q.Pair) := f (e.P.site s.q x)

private lemma swap [Serre.Available.{0}] {f : Bool → e.P.O.Fee} {u : Qty} {batch}
    (th : Theater Q paint u batch j)
    (p : Flash s j (stub e (f false)) (stub e (f true)) d
      (↑(Ω ⊓ b) : Set _)) :
    Funds th.D (e.toll d (f d)) (e.toll (!d) (f (!d))) j b := by
  obtain ⟨E,v,θ,hE,hv,hx,hy,hθ,gap,mv⟩ := p

  have meter (d) : Duty.Meter (E d) := by
    obtain ⟨C,h⟩ := hE d
    refine ⟨⟨C,fun x ↦ ?_⟩,fun x => (h x).1⟩
    rw [abs_of_nonneg (h x).1]
    exact (h x).2
  have pay (d) : e.toll d (f d) = Duty.fee (E d) (v d) ∘ Salary.pick s d := by
    funext x
    cases d
    · exact hx x.1
    · exact hy x.2
  rw [pay,pay]
  refine Duty.Weir.funds (y := Salary.pick s (!d)) th.tight (th.wood d)
    th.grip.pos.le (hv d) (hv (!d)) gap ⟨meter d,meter (!d),hθ,?_⟩
  intro t ht z fit
  rw [th.wages.lust.fits] at fit
  obtain ⟨g,hg,k⟩ := fit.resolve_left (not_le_of_gt ht)
  apply mv t ht g hg
  cases d <;> exact k

variable [Serre.Available.{0}] (hi : i.d = false) (hk : k.d = true)
  (hx : a.left.yaw = 0) (hy : a.right.yaw = 0)
include hi hx hy

lemma booth_par : (booth Q i k).chest a = par Q (width a) a.box := by
  rw [booth_left _ _ _ hy, hi, hx, i.fee_zero]

open ArithmeticShtukas.Glow in
lemma shared (g : Gleaming (par Q (width a) a.box) (row Q (width a) a.box false (i.fee z))
      Ω j) :
    Shared (bourse Q i k) j Ω a z := by
  change Gleaming ((booth Q i k).chest a) ((booth Q i k).chest (surcharge a z)) Ω j
  rw [booth_par hi hx hy, booth_left (a := surcharge a z) _ _ _ hy, hi]
  exact g

include hk
variable [r.U.CI]

lemma crossbar_of (sp : Splendor Q paint)
    (l : FundedRow Q paint i k c (strike a z w false) j)
    (r : FundedRow Q paint i k c (strike a z w true) j)
    (p : let f : Bool → e.P.O.Fee := fun d => if d then k.fee w else i.fee z
      ∀ t : Theater Q paint (width a) a.box j,
        (∀ z, 0 ≤ e.toll z (f z)) →
        Funds t.D (e.toll d (f d)) (e.toll (!d) (f (!d))) j b) :
    Crossbar (bourse Q i k) a j z w d b := by
  let f : Bool → e.P.O.Fee := fun d => if d then k.fee w else i.fee z
  have fund (d) : Fund Q paint d (f d) (width a) j := by
    cases d
    · have := l.left.fund; rw [hi] at this; exact this
    · have := r.right.fund; rw [hk] at this; exact this
  have read (d) : (booth Q i k).chest (strike a z w d) = row Q (width a) a.box d (f d) := by
    cases d
    · rw [booth_left _ _ _ (by rfl), hi]; rfl
    · rw [booth_right _ _ _ (by rfl), hk]; rfl
  obtain ⟨t⟩ := sp.theater l.audience l.broad
  change Reaches ((booth Q i k).chest a) ((booth Q i k).chest (strike a z w d))
    ((booth Q i k).chest (strike a z w (!d))) Ω j b
  rw [booth_par hi hx hy,read,read]
  exact reaches t (fund d) (fund _).valid (p t (fun d => toll_nn sp.basic d (fund _).valid))

lemma crossbar (sp : Splendor Q paint)
    (l : FundedRow Q paint i k c (strike a z w false) j)
    (r : FundedRow Q paint i k c (strike a z w true) j)
    (p : Flash s j (stub e (i.fee z)) (stub e (k.fee w)) d (↑(Ω ⊓ b) : Set _)) :
    Crossbar (bourse Q i k) a j z w d b := by
  apply crossbar_of hi hk hx hy sp l r
  intro f t _
  exact swap t p

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
