module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kollege
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reindex
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hdr.Seam.SeamHdr
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Adornment
public import OAI.NumberTheory.Langlands.Carmine

/-!
# Thin API: lifting along a sparked header

* `Flame`: Header + stamps.
* `Roll`: Portico at a pair of levels (source level ≥ destination level).
  Source is the model **literally reindexed** from the header's model,
  by the canonical level map (`forgetPlain`).
* `Flame.Ok`: Header's in good standing, stamps support Drape
  in the unary case, and availability of `Roll` with all its amenities
  (`Roll.Fair`).
* `guild`: The college of these headers.
* `FlameAPI`: contract for availability of such headers;
  implies college soundness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R}

namespace Model

variable {T : Trait S} (M : Model (Layer.plain S 1) T) {m : ℕ}

/-- Just the base change, to level m, of a model at level 1. -/
def spool (hm : 1 ≤ m) : Model (Layer.plain S m) T :=
  M.reindex ((Layer.plain S m).forgetPlain hm) rfl

def spoolMap (hm : 1 ≤ m) : (M.spool hm).Map M :=
  M.reindexMap ((Layer.plain S m).forgetPlain hm) rfl

lemma spool_equivariant (hm : 1 ≤ m) :
    (M.spool hm).act.Equivariant M.act (M.spoolMap hm).map :=
  M.reindex_equivariant _ _

lemma spool_square (hm : 1 ≤ m) :
    IsPullback (M.spoolMap hm).map (M.spool hm).map M.map
      ((Layer.plain S m).forgetPlain hm).map :=
  M.reindex_square _ _

end Model

namespace Shape.Rattle

/-- An exchange header, with stamps measuring sections on gears. -/
structure Flame (r : S.Rattle) (A : Ordnance S) extends r.Hdr A where
  stamp : r.Hot → EStamp M.gd

variable {r : S.Rattle} {A : Ordnance S} (B : Ordnance r.dst)
  (M : Model (Layer.plain S 1) A.T) (n : ℕ) {m : ℕ}

/-- Portico at a pair of levels. Source level m ≥ destination level n.
Tgt is the destination trivial model at n. -/
structure Roll (r : S.Rattle) (A : Ordnance S)
    (M : Model (Layer.plain S 1) A.T)
    (B : Ordnance r.dst) (m n : ℕ) where
  one_le : 1 ≤ m
  npos : 1 ≤ n
  ge : n ≤ m
  U : Space R.k
  src : U ⟶ (M.spool one_le).space
  arch : Arch (M.spool one_le) (Layer.plain r.dst n) B.T src

variable {B M n}

namespace Roll

variable (p : r.Roll A M B m n)

/-- Reindexed model and forgetful map back to the model at level 1. -/
abbrev spool := M.spool p.one_le

abbrev back := M.spoolMap p.one_le

lemma back_equivariant : p.spool.act.Equivariant M.act p.back.map :=
  M.spool_equivariant p.one_le

/-- Special port. -/
abbrev port := p.spool.port p.src

abbrev foyer := p.spool.foyer p.src

abbrev gate := p.spool.gate p.src

abbrev berth := p.spool.special.gd.restrictMap p.gate

/-- Readout at either end, on the special port. -/
def left : GD.Map p.foyer (S.gd m) (p.gate ≫ p.spool.special.base) :=
  p.berth.trans p.spool.special.baseMap

def right : GD.Map p.foyer (r.dst.gd n) (p.arch.sp ≫
    (B.trivial _).special.base) :=
  p.arch.spMap.trans (B.trivial _).special.baseMap

/-- Readout of a stamp on the special port. -/
def dot (e : EStamp M.gd) : EStamp p.foyer :=
  ((e.pull M.gdSp).pull p.back.special.gdMap).pull p.berth

/-- Exact-roll roof property for actual fibers: through any
port point at the arc, get a matching arrival from the right.
Used to hear the pairs `Responds`. -/
def Floats : Prop :=
  ∀ ⦃F t⦄ ⦃C : Scene S F⦄ ⦃D : Scene r.dst F⦄ (x : C.Framed),
    A.Active C t → r.Agrees C D →
    ∀ u, (M.spool p.one_le).RattleVisit t x.pilot (p.src.app u) →
      ∃ y : D.Framed, r.Tied x.strings y.strings ∧
        y.pilot.badge.g = x.pilot.badge.g ∧
        (B.trivial _).RattleVisit t y.pilot (p.arch.tgt.app u)

/-- Amenities of a roll with this stamp array.

* Geometry of model and slack joint play.
* Transport of visits and arrows (hot-exact case).
* Full joins and reading of stamps on special-fiber port.
-/
structure Lit (e : r.Hot → EStamp M.gd) : Prop where
  polarized : (M.spool p.one_le).Polarized
  loose : (M.spool p.one_le).Loose A.N
  holds : r.Exact A.N → Arch.Holds p.arch A.N B.N
  floats : r.Exact A.N → p.Floats
  seeded (z : r.Hot) : r.Paint z.h p.left p.right (p.dot (e z))

/-- The roll is lit, and prices agree on its special-fiber port. -/
structure Fair (f : r.Flame A) (p : r.Roll A f.M B m n) : Prop
    extends p.Lit f.stamp where
  seam : f.toHdr.Seam (f.M.spoolMap p.one_le) p.arch.spMap

end Roll

namespace Flame

structure Ok (f : r.Flame A) : Prop where
  valid : f.toHdr.Valid
  voltage : f.toHdr.Voltage
  threads : f.toHdr.Threads
  separated ⦃F⦄ ⦃C : Scene S F⦄ ⦃t⦄ : A.Active C t → r.Open C
  unary (z : r.Hot) : r.Solo z.i z.a → ∃ d : Drape f.M, d.e = f.stamp z
  rolls {B : Ordnance r.dst} : r.Match A B →
    ∀ n, 0 < n → ∀ᶠ m in atTop, ∃ p : r.Roll A f.M B m n, p.Fair f

end Flame
end Shape.Rattle

def guild : Kollege where
  accept r A h := ∃ f : r.Flame A, f.Ok ∧ h = f.toHdr

class FlameAPI (R : Roster) : Prop where
  exists_ok {S : Shape R} (r : S.Rattle) (A : Ordnance S) :
    A.Armed → A.Body → ∀ o : r.Spark A, o.Valid → ∃ f : r.Flame A, f.Ok

theorem guild_sound (R : Roster) [FlameAPI R] : guild.Sound R where
  exists_hdr r A a b o ho := by
    obtain ⟨f,h⟩ := FlameAPI.exists_ok r A a b o ho
    exact ⟨_, f, h, rfl⟩
  valid := by rintro S r A g ⟨f,h,rfl⟩; exact h.valid
  voltage := by rintro S r A g ⟨f,h,rfl⟩; exact h.voltage
  threads := by rintro S r A g ⟨f,h,rfl⟩; exact h.threads
  separated := by rintro S r A g ⟨f,h,rfl⟩; exact h.separated

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
