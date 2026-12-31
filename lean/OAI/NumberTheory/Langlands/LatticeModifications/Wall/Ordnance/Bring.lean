module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dinner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bind

/-!
# Common pull to a joint testing rig

Suppose we can pay on a joint testing rig by *a single meter
per side* compatibly with individual legs of movement to that
rig. Then all identities and bounds of finite chamber measurements
can be paid compatibly at sufficiently active inputs with those meters.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Lab Ordnance Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

namespace Ordnance

namespace Quote.Leg
variable {x : A.Quote σ} {y : B.Quote τ} {r : A.Call → B.Call → Prop}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    (j : x.Leg y r f)

def meter (u : Meter y.q) : Meter x.q where
  eval s := u.eval (j.hom.script s)
  blend a b c d := u.blend (j.eligible a) (j.eligible b) (j.eligible c) (j.hom.blend d)

lemma script_after {z} (i : Quote.Leg z x Eq LinearMap.id) (s) :
    (j.after i).hom.script s = j.hom.script (i.hom.script s) := by
  rw [show (j.after i).hom = j.hom.comp i.hom from
    j.good.deskHom_comp i.good x.healthy y.healthy, Desk.Hom.script_comp]

end Quote.Leg

variable {b : A.ChartBook σ} {d : B.ChartBook τ}

def Brings (f : Chord A σ B τ) (x : b.Spot) (y : d.Spot) :=
  ∀ (l : A.Leaf σ), l.book.Unique →
    ∀ (i : l.Home b x.active) (j : Dock l f d y.active),
      x.meter.eval i.load = y.meter.eval j.load

lemma brings_refl (x : b.Spot) : Brings (.refl ..) x x :=
  fun _ u i j => by rw [Dock.pinned trivial u i j]

section
variable {d : A.ChartBook τ} {f : Chord A σ A τ}
    {X Y : A.Rig} {h : b.shelf.Active X} {g : d.shelf.Active Y}
    (p : f.pin)
    (j : (b.quote X h).Leg (d.quote Y g) f.call f.width)
    (r : f.Reserved (b.booking X) (d.booking Y) j.map)
include p r

lemma pin_takes {l : A.Leaf σ} (u : l.book.Unique) (i : l.Home b h) (a : Dock l f d g) :
    j.hom.script i.load = a.load := by
  let c : Dock l f d g := ⟨j.after i.leg, r.after i.reserved⟩
  rw [Dock.pinned p u a c]
  exact (j.script_after i.leg l.script).symm

lemma pin_brings (m : Meter (d.q Y)) :
    Brings f (b := b) (d := d) ⟨X,h,j.meter m⟩ ⟨Y,g,m⟩ :=
  fun _ u i a => congrArg m.eval (pin_takes p j r u i a)

end

/-- For example on actual arithmetic testing data, the hypothesis here
may hold simply by extensionality of payment (prices on Calls). -/
lemma meter_brings {f : Chord A σ B τ} {X Y} {h : b.shelf.Active X} {g : d.shelf.Active Y}
    (j : (b.quote X h).Leg (d.quote Y g) f.call f.width) (m : Meter (d.q Y))
    (e : ∀ (q : A.Quote σ) (a w : q.Leg (d.quote Y g) f.call f.width)
      (s), q.q.dir.Eligible s → m.eval (a.hom.script s) = m.eval (w.hom.script s)) :
    Brings f (b := b) (d := d) ⟨X,h,j.meter m⟩ ⟨Y,g,m⟩ :=
  fun l _ i a =>
    (congrArg m.eval (j.script_after i.leg l.script).symm).trans
      (e _ _ a.leg _ l.eligible)

namespace Offer.Menu

variable {w : A.Offer σ} {P : A.D.Batch} {s : Finset ℤ} {k : ℤ}
    (menu : w.Menu P s k) (v : w.Valid b)
    {f : Chord A σ B τ}
include menu v

lemma bring_plate {x : b.Spot} {y : d.Spot} (e : Brings f x y)
    (a : w.House P s k b x.active) (p : w.Serve P s k f d y.active) (c) :
    plate a c x.meter.eval = plate p c y.meter.eval :=
  Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (e _ (menu.unique v i) (a i) (p i))

/-- Pay any joint reading of this menu (by compatible legs)
via ordinary chamber printed price. A representative of the fare
germ at weight P.step c. -/
lemma bring_printed (g : b.Scaffold) :
    ∀ᶠ x in b.season, ∀ y : d.Spot, Brings f x y →
      ∀ (p : w.Serve P s k f d y.active) (c),
        w.printed b P s k c x = plate p c y.meter.eval := by
  filter_upwards [ChartBook.high.eventually (menu.serves v g)] with x h y e p c
  obtain ⟨a⟩ := h x.active
  exact (menu.see v a _ _).trans (menu.bring_plate v e a p c)

end Offer.Menu
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
