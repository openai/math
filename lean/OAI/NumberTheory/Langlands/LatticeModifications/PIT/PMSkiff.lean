module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastTender
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DraftDrawer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FireSupport

/-!
# Clearing diagrams for PIT trials

Regular sheet prefix, receipts for every payload.
We impose the high constraint on **all** source packets, including
the distinguished head packet.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}

namespace Challenge

open CategoryTheory.Langlands

variable (c : Challenge M d)

abbrev crewIndex := Fidx.sum .one c.src

abbrev captain : c.crewIndex := Sum.inl ()

@[instance_reducible]
def men : c.crewIndex → Sheet M.N D
  | Sum.inl _ => d.sheet M
  | Sum.inr j => c.port j

@[instance_reducible]
def muster (k) : ∀ j, MX M (c.men j).box (c.dest k).box
  | Sum.inl _ => c.aim k
  | Sum.inr j => c.via j k

end Challenge

variable [AddCommGroup D] {c : Challenge M d}

structure KSkiff (c : Challenge M d) where
  office : Office M D
  paper : Paper M.R
  adder : paper.Storage
  lead : Sheet M.N D
  depth : ℕ
  receipts (z : Batch M.N) : Receipts M (lead.box.mul z)

namespace KSkiff

variable (s : KSkiff c)

abbrev row (k j) := (c.muster k j).wl s.lead.box

abbrev lamp := s.office.lamp

abbrev eye (i) := (s.lamp i).eye

abbrev shifted (z : Sheet M.N D) := s.lead * z

abbrev crate (z : Sheet M.N D) := (s.shifted z).box

abbrev load (i) := fun j => s.crate (c.men j) i

abbrev port (i) := fun k => s.crate (c.dest k) i

def limit (i) (z : Sheet M.N D) (t : Bool) :=
  s.office.slice (s.shifted z) t (s.receipts z.box) i ⊔
    (s.office.ink i).foot _ s.depth

abbrev packet (i) (z) := (s.adder i).packet (s.eye i) (s.crate z i)

abbrev hull (i) := (s.adder i).deck (s.load i)

abbrev head (i) := s.packet i (d.sheet M)

abbrev pr (i) := (s.hull i).proj c.captain

abbrev mat (i) := fun k j => s.row k j i (s.office.mask i)

abbrev keel (i) := (s.adder i).keel (s.eye i) (s.load i)

def hold (i) :=
  (s.adder i).bilge (s.eye i) (s.load i) (s.port i) (s.mat i)
    (fun j => s.limit i (c.men j) false)
    (fun k => s.limit i (c.dest k) true)

lemma hold_le (i) : s.hold i ≤ s.keel i := inf_le_left

lemma hold_pr (i) :
    ((s.eye i).eval.map (s.pr i)).push (s.hold i) ≤ (s.head i).q.hi :=
  (Mor.push_mono _ (s.hold_le i)).trans ((s.adder i).keel_proj ..)

abbrev View (i) (D) := Coat.Film (s.eye i) (s.paper.ink i).toMedium D

def miss (i) {H} (z : s.View i H) :=
  gap (z.wash _ (s.head i).q.hi)
    ((z.sp ((M.bench i).F.map (s.pr i))).push (z.wash _ (s.hold i)))

variable (c) (o : Office M D) {p : Paper M.R} (v : p.Storage)
variable (b : TestCase M D) (r : Region M) (n : ℕ)

@[instance_reducible]
def short : KSkiff c :=
  ⟨o,p,v,b.caster.sheet M,n,fun _ => padlock r _⟩

@[instance_reducible]
def long : KSkiff c :=
  ⟨o,p,v,b.ctx.sheet,n,fun z => b.dress (padlock r (b.short z))⟩

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

end
end

/-! Support of annual clearing diagrams. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}

open Filter

/-- Depth acts passively. -/
def Lamp.Tickable {B : Bench} (p : Lamp B) :=
  ∀ X, ∃ t : Mor X X, p.eval.map t = p.τ.app _

lemma Lamp.Tickable.drawer {B : Bench} {p : Lamp B} (h : p.Tickable)
    (X : B.N) (r) (n) : Drawer (p := p) r (p.film.foot (p.eval X) n) := by
  obtain ⟨t,ht⟩ := h X
  obtain ⟨u,hu⟩ : ∃ u : Mor X X, p.eval.map u = p.film.force _ n := by
    induction n with
    | zero => exact ⟨_,p.eval.map_aid _⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨t ≫ₐ u, by rw [p.eval.map_seq,ht,hu]; rfl⟩
  exact ⟨_,_, B.s.supports_passive r u, congrArg Mor.range hu⟩

variable [AddCommGroup D] {c : Challenge M d}
variable {ι : Type} {o : Office M D} (e : Edict M D ι)
variable (f : o.Fluent e.st e.head) (ticks : ∀ i, (o.lamp i).Tickable)
variable (r : Region M) (hr : BankZone e.st.U r)
include f ticks hr

private lemma drawer_limit (n) (z : Sheet M.N D) (hz : MarkedFee e.st e.head z) (t) :
    ∀ᶠ i in e.st.U.f, Drawer (p := o.lamp i) (r i)
      (o.slice z t (padlock r z.box) i ⊔ (o.ink i).foot _ n) := by
  have cov := hz.cover (e := { e with region := r }) f hr t
  filter_upwards [hr,cov] with i hi ci
  exact (Chart.drawer _ _ (f.aboard.full i).toGood hi ci).sup ((ticks i).drawer ..)

lemma KSkiff.drawer_short {p : Paper M.R} (v : p.Storage) (b : TestCase M D) (n : ℕ)
    (src : ∀ j, MarkedFee e.st e.head (b.caster.sheet M * c.men j))
    (dst : ∀ k, MarkedFee e.st e.head (b.caster.sheet M * c.dest k))
    (useRow : ∀ k j, (c.muster k j).Uses e.st.U r) :
    ∀ᶠ i in e.st.U.f, Drawer (p := o.lamp i) (r i) ((short c o v b r n).hold i) := by
  have src := eventually_all.mpr fun j => drawer_limit e f ticks r hr n _ (src j) false
  have dst := eventually_all.mpr fun k => drawer_limit e f ticks r hr n _ (dst k) true
  have uses := eventually_all.mpr fun k => eventually_all.mpr fun j =>
    (useRow k j).wl (b.caster.sheet M).box
  filter_upwards [hr,src,dst,uses] with i hi si di ui
  refine (v i).drawer_bilge _ _ _ _ _ _ hi (f.aboard.full i).rich si di ?_
  exact fun k j => Machine.supports_fire _ _ _ (ui k j _)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
