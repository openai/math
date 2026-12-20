/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Ticket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station.Ticket

variable {z : Station} {s t : Slot} {x y : ℝˢ} {i j : ℕˢ}
  (a : z.Ticket s x i) {p : HPrime} {M N : Swatch}

include a

theorem height_bound :
    z.height (z.perron s x i).ker.zone ≤ z.G.res (x*s.nu + z.K0 * s.self) := by
  rw [a.perron_ker]; exact z.ht_ev a.live a.wide

def root : Back z (z.X s) (z.Y₂ s) where
  wire := z.w
  cold := .ofProj _ (z.perron s x i)
  hot p := .ofProj _ (z.ey₂ s p x)
  legal_out := by legal
  legal_hot' := by legal
  good := a.perron_surj
  good_hot hp := (z.ey₂_wide a.live hp a.wide).1
  size := z.V_small _
  cost := by
    change z.r.Mod (z.height (z.perron s x i).ker.zone)
    have h : 0 ≤ z.height (z.perron s x i).ker.zone := z.Q.ht_nonneg ..
    rtrop [a.height_bound]
  flat := by rw [Stage.pull_top]; exact z.ht_v x
  bot hp := by
    change z.red₂ _ (z.perron s x i).ker.zone = (z.ey₂ s _ x).ker.zone
    rw [a.perron_ker]
    exact (z.ey₂_wide a.live hp a.wide).2.symm
  top hp := by rw [Stage.pull_top, Stage.pull_top]

theorem pour_valid (m : Mode) (hp : z.Has p) :
    (Portal.mount (z.pour s p i m)).Valid z.B :=
  Portal.valid_mount (z.pour s p i m)
    (z.roll_le_tray a.live hp a.seat m)
    (z.pour_surj a.live hp a.seat m) (z.pour_ker a.live hp a.seat m)

abbrev cover (M : Swatch) : Cover z.yard (z.X s) (fun p => z.Y s p (M p)) where
  hot := z.Y₂ s
  root := a.root.label
  way p := .mount (z.pour s p i (M p))
  legal_out := by legal
  legal_way' := by legal
  valid := fun {p} hp => a.pour_valid (M p) hp

/-- Deck bundle. -/
def deck (M : Swatch) : z.curve.Bundle (z.X s) (fun p => z.Y s p (M p)) :=
  (a.cover M).label

omit a in
@[legal] theorem legal_deck : Legal (@deck z) := by unfold deck cover root; legal

theorem straight : (a.cover (z.untwist i .canon)).Straight := by
  intro p hp
  change (Portal.mount (z.pour s p i _)).lattice = (z.Y₂ s p).rollIm _
  rw [Portal.lattice_mount,z.untwist_at]
  exact z.tray_unwind a.live hp a.seat

theorem arrow (b : z.Ticket t y j)
    {f : z.X s ⟶ₕ z.X t} {f' : ∀ p, z.Y s p (M p) ⟶ₕ z.Y t p (N p)}
    (g : ∀ p, z.Y₂ s p ⟶ₕ z.Y₂ t p) (h : a.root.label.Arrow b.root.label f g)
    (hm : ∀ p, z.Has p → Mounts (g p) (f' p) (z.pour s p i (M p)) (z.pour t p j (N p))) :
    (a.deck M).Arrow (b.deck N) f f' :=
  ⟨g,h,fun p hp => (hm p hp).maps⟩

theorem spec (b : z.Ticket t y j) (hp : z.Has p)
    {f : z.X s ⟶ₕ z.X t} {f' : z.Y s p (M p) ⟶ₕ z.Y t p (N p)}
    (g : ∀ p, z.Y₂ s p ⟶ₕ z.Y₂ t p) (h : a.root.label.Arrow b.root.label f g)
    (hm : Mounts (g p) f' (z.pour s p i (M p)) (z.pour t p j (N p))) :
    (a.deck M).Spec (b.deck N) p f f' :=
  Cover.spec (a := a.cover M) (b := b.cover N) (h.spec hp) hm.maps

theorem shrink (hm : z.Worn M) (hn : z.Worn N) (h : z.Under s M N) :
    (a.deck N).Shrink (a.deck M) (fun p => z.changeY s p (M p) (N p)) :=
  (a.cover N).shrink (a.cover M).way (a.cover M).legal_out (a.cover M).legal_way'
    (a.cover M).valid (fun p => z.changeY s p (M p) (N p)) (by legal)
    (fun p hp => (z.pour_sub a.live hp a.seat (hm p hp) (hn p hp) (h p hp)).maps)

theorem spec_sub (hp : z.Has p) (hm : z.Valid (M p)) (hn : z.Valid (N p))
    (h : z.Sub s p (M p) (N p)) :
    (a.deck M).Spec (a.deck N) p (Hom.id _) (z.changeY s p (M p) (N p)) :=
  a.spec a hp _ a.root.label.arrow_id (z.pour_sub a.live hp a.seat hm hn h)

end Station.Ticket
end OAI.NumberTheory.RankCircuits.Square
