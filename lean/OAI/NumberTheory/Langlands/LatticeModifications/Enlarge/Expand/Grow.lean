module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.BridgeCore
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Mount
import OAI.NumberTheory.Langlands.Porthole.Relocation
import OAI.NumberTheory.Langlands.TFunAcross
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Strictifying a Hoist

Grow an Extension from a Hoist. We want the evaluation of old wires in
the larger category to be *literally* the old evaluation followed by the
push functor. At the same time we want the storage operations, whiskering
and support predicates of the larger stock. Transport the larger stock data
across the natural isomorphism. To minimize bookkeeping at further changes
of wire type we provide the transport as itself a Mount (back to the
larger stock).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
open scoped Ac

variable {N : Ac} [Tensor N] {S T : Store}
  {W : Stock N S} {V : Stock N T}

namespace Hoist
variable (m : Hoist W V)

abbrev composite := W.F.seq m.push

structure Adjust where
  port : Porthole m.composite
  weight : port.W = V.port.W
  ctrl : port.ten.Controller T
  e : port.Emb V.port
  cuts {X} (a : Sb (m.composite X)) : (m.iso.app X).hom.push a = e.sb a
  moves (j) {X} (a : Sb (m.composite X)) :
    e.sb ((ctrl.run j).wireSb a) = (V.ctrl.run j).wireSb (e.sb a)

theorem exists_adjust : Nonempty (Adjust m) := by
  have hi : m.iso.ppHom.Injective := fun _ => (m.iso.app _).hom_monic.push_injective
  have hs : m.iso.ppHom.Surjective := fun _ a =>
    ⟨(m.iso.app _).hom.pull a, (m.iso.app _).hom_epic.push_pull _⟩
  obtain ⟨p, h, e, he⟩ := V.port.relocate m.iso.ppHom hi hs V.port.pos (fun a =>
    congrArg (· / V.port.W) ((len _).sb_push_monic (m.iso.app _).hom_monic a))
  have hse : e.hom.Surjective := he ▸ hs
  obtain ⟨c, hc⟩ := e.exists_controller hse V.ctrl
  refine ⟨⟨p, h, c, e, ?_, hc⟩⟩
  intro X a
  change m.iso.ppHom a = e.hom a
  rw [he]

/-- Auxiliary choice of data. -/
def adjustment : Adjust m := (m.exists_adjust).some

@[implicit_reducible]
def adjusted : Stock N T where
  C := V.C
  F := m.composite
  port := m.adjustment.port
  ctrl := m.adjustment.ctrl

@[implicit_reducible]
def remount : Mount m.adjusted V (.id T) where
  e := m.adjustment.e
  moves := m.adjustment.moves
  supports h := by exact (m.adjustment.e.supports_sb_iff m.adjustment.moves ..).mpr h
  push := AF.id _
  scales := AF.scales_id _
  iso := m.iso
  cuts a := by rw [AF.id_sub]; exact m.adjustment.cuts a

variable {X Y : N}

theorem active_ext {C : Ac} {F : AF N C} {a b : Active F}
    (h : ∀ X Y (f : Mor (F X) (F Y)) Z, a.wr f Z = b.wr f Z) : a = b := by
  cases a
  cases b
  congr 1
  funext X Y f Z
  exact h X Y f Z

theorem adjusted_active : m.adjusted.A = m.active :=
  active_ext (fun _ _ f Z => m.remount.push_wr f Z)

theorem adjusted_move (j) (f : m.adjusted.arr X Y) :
    m.read (m.adjusted.stored.move j f) = V.stored.move j (m.read f) :=
  m.remount.moves_arrow j f

theorem adjusted_supports (r : T.Region) (f : m.adjusted.arr X Y) :
    m.adjusted.stored.Supports r f ↔ V.stored.Supports r (m.read f) := by
  refine ⟨fun h => m.remount.supports_arrow h, fun h j k a => ?_⟩
  apply m.read.injective
  rw [m.adjusted_move, m.adjusted_move]
  exact h a

/-- Support preservation from region r to region R under promotion. -/
def Into (r : S.Region) (R : T.Region) : Prop :=
  ∀ ⦃X Y⦄ ⦃f : W.arr X Y⦄, W.stored.Supports r f →
    V.stored.Supports R (m.read (m.push.map f))

/-- Seed region assignment. -/
structure Designation where
  seed : S.Region → T.Region
  into : ∀ r, m.Into r (seed r)

/-- To assign specifically at one region, just send the others to top. -/
theorem designate (r : S.Region) (R : T.Region) (h : m.Into r R) :
    ∃ d : m.Designation, d.seed r = R := by
  classical
  refine ⟨⟨fun i => if i = r then R else ⊤, ?_⟩, ite_eq_left rfl⟩
  intro i
  split
  · subst i; exact h
  · intro _ _ _ _; exact V.stored.supports_top _

variable (d : m.Designation)

/-- Extension using the conjugated stock. -/
@[implicit_reducible]
def grow : Extension W where
  T := T
  seed := d.seed
  H := { C := V.C }
  push := m.push
  scales := m.scales
  port := m.adjusted.port
  ctrl := m.adjusted.ctrl
  whisker f Z := by
    change _ = m.adjusted.A.wr _ _
    rw [m.adjusted_active, m.push_wr]
  supports h := (m.adjusted_supports ..).mpr (d.into _ h)

theorem grow_marked (r s) (h : Disjoint r s → m.Into s (d.seed r)ᶜ) :
    (m.grow d).Marked r s :=
  fun hrs _ _ _ a => (m.adjusted_supports ..).mpr (h hrs a)

theorem grow_sound [V.Sound] : (m.grow d).V.Sound where
  unit := m.adjustment.weight.trans (Stock.Sound.unit (W := V))
  avail r hr := by
    obtain ⟨X, h⟩ := Stock.Sound.avail (W := V) r hr
    exact ⟨X, (m.remount.e.asSpec.rank_eq _).trans h⟩
  rich := Stock.Sound.rich (W := V)
  split := Stock.Sound.split (W := V)

end Hoist

namespace Mount
variable {ρ : S.Hom T} (m : Mount W V ρ) (x : T.Region)

/-- Designate seed regions: image of original plus extra x. -/
@[implicit_reducible]
def plus : m.Designation where
  seed r := ρ.region r ⊔ x
  into _ _ _ _ h := (m.supports_arrow h).mono le_sup_left

theorem plus_marked (r s) (hx : Disjoint x (ρ.region s)) :
    (m.grow (m.plus x)).Marked r s := by
  apply m.grow_marked
  intro hrs X Y f h
  have d : Disjoint (ρ.region r ⊔ x) (ρ.region s) :=
    (ρ.disjoint hrs).sup_left hx
  exact (m.supports_arrow h).mono d.symm.le_compl_right

end Mount
end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
