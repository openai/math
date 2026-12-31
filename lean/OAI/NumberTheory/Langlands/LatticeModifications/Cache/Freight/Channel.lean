module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Cove
public import OAI.NumberTheory.Langlands.LatticeModifications.ExactSends

/-! Second canal: monotone year and equal mass. For literal-price crossings with synchronized markers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


open Tube

/-- Year signature allowing exact revenue transfer along any paid Tape. -/
structure Level (s : PIT.Station I) (x : Qty) (m : I → Marker) (p q : Batch M.N) : Prop where
  years : ∃ y z c, Swell M s x p y m c ∧ Swell M s x q z m c ∧
    ∀ᶠ i in s.U.f, y i ≤ z i

section
variable {s t u : PIT.Station I} {x y : Qty} {m n o : I → Marker}
    {p q p' q' : Batch M.N}
omit [Serre.Available]

theorem Level.left (h : Level s x m p q) : Froth s x m p :=
  let ⟨_,_,_,w,_⟩ := h.years
  ⟨_,_,w⟩

theorem Level.right (h : Level s x m p q) : Froth s x m q :=
  let ⟨_,_,_,_,w,_⟩ := h.years
  ⟨_,_,w⟩

theorem Froth.level (h : Froth s x m p) : Level s x m p p :=
  let ⟨_,_,w⟩ := h.swell
  ⟨_,_,_,w,w,.of_forall fun _ => le_rfl⟩

theorem Level.joint {j : s.Fork t u} (sync : j.Sync m n o)
    (h : Level s x m p q) (k : Level t y n p' q') (d : Bool) :
    Level u (x+y) o (joint d p p') (joint d q q') :=
  let ⟨_,_,_,a,b,e⟩ := h.years; let ⟨_,_,_,c,w,f⟩ := k.years
  ⟨_,_,_,sync.joint_swell d a c,sync.joint_swell d b w,
    ((j.lift e).and (j.symm.lift f)).mono fun _ z => add_le_add z.1 z.2⟩

end
namespace Tube.Cove
variable {a : Tube l H M} {z : Recipe a.U a.lamps Z} (c : Cove a z)
variable (x : Qty) (y : T → Qty) (m n o : I → Marker)

abbrev lane : Lane a.U (M := M) c.A where
  node := Froth c.left x m
  port h := (c.basin.lane x).port (h.boats c.lpad c.lM)
  ok {p q} _ := Level c.left x m p q

abbrev rudder : Lane a.U (M := M) c.B where
  node := Froth c.right x n
  port h := (c.basin.symm.lane x).port (h.boats c.rpad c.rM)
  ok {p q} _ := Level c.right x n p q

abbrev channel (d : Bool) (sync : c.fork.Sync m n o) : a.Canal d where
  toBuoy := (c.canal d x y).toBuoy
  stationary := c.lane x m
  moving t := c.rudder (y t) n
  chart := {
    E := fun t p q g => Level (a.st c.s) (x+y t) o p q ∧ ∃ f, mealMap a.U a.lamps f = g
    P := fun _ _ => True }
  cross _ _ _ _ _ h k :=
    ⟨trivial,trivial,
      c.basin.harbor.static_iso ((c.lane _ m).port h.left) ((c.rudder _ n).port k)
        c.basin.bright d ((c.lane _ m).port h.right) h.paid,
      Level.joint sync h.ok (Froth.level k) d, _,rfl⟩
  along _ _ _ _ _ h k :=
    ⟨trivial,trivial,
      c.basin.harbor.dyn_iso ((c.lane _ m).port h) ((c.rudder _ n).port k.left)
        c.basin.bright d ((c.rudder _ n).port k.right) k.paid,
      Level.joint sync (Froth.level h) k.ok d,_,rfl⟩

variable {x y m n o} [GeneralizedBooleanAlgebra Z]

theorem earn_channel {d : Bool} {sync : c.fork.Sync m n o}
    {p q : Parcel T M} {i : a.obj p ≅ a.obj q} {fee}
    (g : z.Good (a.st c.s) c.wide fee)
    (path : (c.channel x y m n o d sync).manifest.Path i)
    {cost : T → Qty} (w : ∀ᶠ t in l, cost t = x+y t ∧ c.wide (x+y t)) :
    Earn (a.collateral z cost p) (a.collateral z cost q) i := by
  refine Chart.earn _ path c.exact_ _ _ (w.mono ?_)
  rintro t ⟨eq,h⟩ j route b
  rw [eq]
  refine Tide.Route.push (fun p => z.k (x+y t) p b) ?_ route
  rintro p q _ _ u ⟨level,f,e⟩
  obtain ⟨_,_,_,l,r,a⟩ := level.years
  rw [← e]
  exact g.sends_exact h l r a f (by rw [e]; exact ⟨u.inv,u.hom_inv,u.inv_hom⟩) b
