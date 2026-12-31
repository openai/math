module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Broad

/-!
# Comparing with visitors, via Parley

An eye, its visitor comparison even before H0, and compatibility
on the readings at all live seeds, even with spectator.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  (g : Pattern D₀)

local notation "O" => D₀.O
local notation "P" => port g
local notation "Y" => g.gauge.ink

variable {g}

set_option backward.isDefEq.respectTransparency.types false in
/-- Enhancement comparison, specifying readings through a Relay.
Our interest is that the effect on actual evaluations at live seeds
is always given by a spectator square. -/
structure Visit (loose : Bool) (x y : Line g) where
  via : WhFull.Relay loose x.toPoint y.toPoint
  iso : x.seen ≅ y.seen
  gel : x.gear.Gel y.gear iso
  reads j (k : y.live j) :
    iso.hom.app ((P).earned c j) ≫ (y.frame j k).hom =
      (x.frame j (via.live j k)).hom ≫ (Y).up.map (via.raw j k).hom

namespace Visit
variable {b : Bool} {x y : Line g} (v : Visit b x y)

abbrev cmp := x.induced y v.iso

theorem agrees (e : Spool f U) : x.Agrees y e v.cmp :=
  square _ _ _ _

/-- After H0, the same formula all the way to the value (the one
immediately before using the identification with the passive thread). -/
theorem value (j k) :
    (v.cmp.app ((P).earned c j)).hom ≫ₐ (y.value j k).hom =
      (x.value j (v.via.live _ k)).hom ≫ₐ (v.via.raw j k).hom :=
  x.settle y _ _ _ _ (v.reads j k)

/-- Thus even through wires. -/
theorem change (j k) :
    (x.row j (v.via.live _ k)).hom ≫ₐ (x.change y v.cmp j (v.via.live _ k) k).hom =
      (v.via.raw j k).hom ≫ₐ (y.row j k).hom := by
  change _ ≫ₐ ((x.row j _).inv ≫ₐ (x.value j _).inv) ≫ₐ
    (v.cmp.app _).hom ≫ₐ (y.value j _).hom ≫ₐ _ = _
  erw [Mor.seq_assoc,IsoA.hom_inv_seq,← Mor.seq_assoc ((v.cmp.app _).hom),v.value,
    Mor.seq_assoc (x.value j _).hom,IsoA.inv_hom_seq]

end Visit

/-- We care particularly about widths in some scope: then we can compare
using an eye. -/
def Invited (b : Bool) (y : Line g) : Prop :=
  y.rank = 1 → ∀ a : (O).Scope, a.Allows y.width 0 →
    ∃ i : a.Eye, Nonempty (Visit b (legacy g i.p) y)

theorem invited {b} {y : Line g} {q : (O).Token}
    (r : WhFull.Relay b (legacy g q).toPoint y.toPoint) :
    Invited b y := by
  intro one a w
  obtain ⟨i,j,k⟩ := r.enhanced one
  refine ⟨⟨q,r.rank.trans one,?_⟩,⟨⟨r,i,j,k⟩⟩⟩
  rw [← r.width] at w
  rw [show (O).fee q = 0 from Subsingleton.elim (α := Idle) ..]
  exact w

namespace Supplies

variable {s : ℕ → ℕ} (u : Supplies g s)
  {π : (I → Tokens) → Prop} (a : (stock (port g) π).Arsenal s)
  {e : (port g).Extension} (cert : e.Certified) {z : (port g).Sibling c e}

theorem visit_strict (pal : WhFull.Parley P s) (w : (P).Monitor s Y π z)
    (p : (stock P π).Packet) :
    Invited false (u.strict a cert w p) := by
  obtain ⟨q,⟨r⟩⟩ := pal.strict (good g) a cert (sight g) w p
  exact invited (q := q.left) r

theorem visit_loose (pal : WhFull.Parley P s) (w : WhFull.LooseWatch P Y s π z)
    (p : (stock P π).PacketL) :
    Invited true (u.loose a cert w p) := by
  obtain ⟨q,⟨r⟩⟩ := pal.loose (good g) a cert (sight g) w p
  exact invited (q := q.left) r

end Supplies

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp
