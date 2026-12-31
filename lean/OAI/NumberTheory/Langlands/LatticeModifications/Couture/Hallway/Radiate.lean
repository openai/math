module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.Nexus
public import OAI.NumberTheory.Langlands.LatticeModifications.Plash
public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Candel

import OAI.NumberTheory.Langlands.LatticeModifications.OpalPlus

/-!
# Opals across a horizontal move

For any baked move of the Nexus (horizontal source, passive route,
arbitrary family of target looks), given opals traveling the passive
route, the resulting torch assignments twinkle and plash, without any
specific agendas or apertures.

This is on the *narrow* lamp at the view in question.
Assume good actors (official, conductive and keyed) on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Supply Emission XP Filter

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y : WireSys B.N}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (h : Hallway M g)

abbrev candle (z : Look M X) (o : B.Opals S X) :
    Torch (h.year z) (h.year z).lamp :=
  (o.treasury h.shop z.y).torch z.v

abbrev lights (w : J → Look M Y) (q : J → B.Opals S Y) :
    Narrow (h.years w) :=
  fun j => h.candle (w j) (q j)

abbrev CanGlow (z : Look M X) :=
  z.y.Conductive ∧ (z.y.actor h.shop).Staffed

variable [Reamp.{0}] [Serre.Available.{0}] [RankQuotients.{0}]

variable {h} {d : RankDress X.op M} {w : J → Look M Y} {q : J → B.Opals S Y}
  (og : h.shop.Official)
  (a : h.CanGlow (h.look d))

include og a

theorem Baked.radiate {p : J → X.Spec Y} {o : B.Opals S X}
    (bk : h.Baked d V w p)
    (l : ∀ᶠ j in V.f, h.CanGlow (w j))
    (z : o.Through (facet V p) q) (f : Face) (m n ok) :
    let φ := ((h.tour d V w p).day V).foot m n ok
    Twinkle φ f (h.candle (h.look d) o) (h.lights w q) ∧
    Plash φ f (h.candle (h.look d) o) (h.lights w q) := by
  have k := bk.printed.ticket m n ok
  have v := Crystal.valid (Crystal.of_op (Crystal.of_comp bk.crystal))
  have c : Backdrop.Opals.Covers (x := (h.look d).y) (v := (h.look d).v)
      (y := fun j => (w j).y) (v' := fun j => (w j).v)
      (h.tour d V w p) (facet V p) :=
    fun _ _ _ hrel => (d.course_cursor ..).tracks hrel
  exact ⟨Backdrop.Opals.twinkle og a.1 a.2 l v c z k f,
    fun r s A ha _ pa => Backdrop.Opals.twinkle_range og a.1 a.2 l v c z k r s A ha pa⟩

theorem Done.radiate {p : Route I J X Y} {b : U.Branch V} {o : I → B.Opals S X}
    (dn : h.Done d b w p)
    (l : ∀ j, h.CanGlow (w j))
    (z : ∀ᶠ i in U.f, (o i).Through (facet (b.over i) (p i)) q)
    (f : Face) (m n) :
    let t := h.lights (fun _ => h.look d) o
    Twinkles (h.shift d b w p).calendar f t (h.lights w q) m n ∧
    Plashes (h.shift d b w p).calendar f t (h.lights w q) m n := by
  constructor
  · filter_upwards [dn,z] with i bk u ok using
      (bk.radiate og a (.of_forall l) u f (m i) n ok).1
  · filter_upwards [dn,z] with i bk u ok using
      (bk.radiate og a (.of_forall l) u f (m i) n ok).2

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway
