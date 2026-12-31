module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Trim
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.SinglePin
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.ShelfSingle
public import OAI.NumberTheory.Langlands.BT.AptAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Quota
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Extinguish
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Paint

/-!
# From one ordinary badge to general unary saturation

Provided Home constant levels have upper bounds by wage and don't change
if the anchor constraint is deepened. These will come from the warrant upper.

The remaining step (here hypothesis `build`) either uses just one
badge in an ordinary slot or earns the full wage given the shelf law
in this same hall for reservations restricted to the fastest chip.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

variable [Serre.Available.{0}]

namespace Hall

/-- Ordinary single badge situation. -/
structure Spark (h : Hall u l) : Prop where
  one : ∃ b, h.A = {b}
  ord : (h.y h.j).Ordinary

def HotAsh (h : Hall u l) := ∀ Q, h.Flash Q → h.Shelf Q

def Lower (h : Hall u l) (P : Reserve) : Prop :=
  ∀ c : ℝ, 0 < c → c * h.wage P ≤ (h.tone P).level h.home c

/-- Upper complements to `Lower`, including deep mooring stability. -/
structure Top (h : Hall u l) (P : Reserve) : Prop where
  rich : (h.tone P).Rich h.home
  shelf : h.Lower P → h.Shelf P
  deep (a) {c D : ℝ} : 0 < c → 0 < D →
    (h.tone P).Covers a (h.r.Below u.U h.A D) (fun _ => c) →
    (h.tone P).Covers a h.home (fun _ => c)

end Hall

namespace Fixture

structure Burns (u : Fixture f) (l : S.Scope p) : Prop where
  top (h : Hall u l) (div : h.q.Divided) (P : Reserve)
    (live : h.r.Live u.U P h.A) : h.Top P
  build (h : Hall u l) (div : h.q.Divided) (how : h.Spark ∨ h.HotAsh) (P : Reserve)
    (live : h.r.Live u.U P h.A) : h.Lower P


variable [BT.AptAPI.{0}]

private def room {y} {r : Station u.I l y} {A} {j}
    (valid : r.Valid u.U A) (slots : A.slots = {j}) : Hall u l :=
  ⟨y,j,r,A,slots,valid,valid.capsule_valid (fun i => (u.member i).toValid.rankLaw) _⟩

namespace Burns

variable (g : u.Burns l) (pin : f.SinglePinLaw l)
include g

private lemma one (h : Hall u l) (div : h.q.Divided) {b} (hb : h.A = {b}) {P}
    (live : h.r.Live u.U P h.A) : h.Lower P := by
  intro c cp
  let s := h.r.s0.side b.col
  have hs : ∀ b ∈ h.A, h.r.s0.side b.col = s := by simp [hb,s]
  let k := room (extinguish_valid h.valid hs) h.slots
  have kd : k.q.Divided := .inl rfl
  obtain ⟨D,d,go⟩ := extinguish_covers h.valid hs u.vox P _ (h.cap P) (k.cap P) u.v c cp.le
  refine (g.build k kd (.inl ⟨⟨b,hb⟩,rfl⟩) P live c cp).trans (rk_mono ?_)
  have xt := g.top h div P live
  have yt := g.top k kd P live
  apply (yt.rich.forms (.const (Station.isOpen_home ..) c)).le
  exact yt.deep _ cp d (go _ (xt.rich.forms (.const (Station.isOpen_home ..) c)).covers)


include pin

private lemma hotAsh (h : Hall u l) (div : h.q.Divided) : h.HotAsh := by
  intro P flash
  have tp := g.top _ div _ flash.live
  apply tp.shelf
  obtain ⟨b,fast,only,persists⟩ := flash.fastest
  have slots : h.A.slots = {b.slot} := (h.here fast.1).symm ▸ h.slots
  have ds : ({b} : Badges).slots = {h.j} := by simp [Badges.slots,h.here fast.1]
  let k := room (h.valid.singleton fast.1) ds
  have live : h.r.Live u.U P {b} := by
    intro z _ a fa
    have := (Badges.mem_atSlot.mp fa.1).1
    rwa [Finset.mem_singleton.mp this]
  have low := g.one k div (b:=b) rfl live
  have rich := (g.top k div _ live).rich
  intro c cp
  apply (div_le_div_iff_of_pos_right h.sigma_pos).mp
  have e : h.wage P / h.σ = k.wage P / k.σ := mono_ratio fast.1 slots (fun _ _ => only _)
  rw [mul_div_assoc,e,← mul_div_assoc]
  exact ((div_le_div_iff_of_pos_right k.sigma_pos).mpr (low c cp)).trans
    (pin _ _ _ _ _ u.has h.valid slots fast u.width rich tp.rich c cp)

private lemma shelf (h : Hall u l) (div : h.q.Divided)
    {P} (live : h.r.Live u.U P h.A) : h.Shelf P :=
  (g.top _ div _ live).shelf (g.build _ div (.inr (g.hotAsh pin _ div)) _ live)

end Burns
end Fixture

theorem shelfSingle [BT.AptAPI.{0}] (rig : f.Rigorous)
    (pin : f.SinglePinLaw l) (g : ∀ u : Fixture f, u.Burns l) :
    f.ShelfSingle l FieldSetup.Scope.Quake.Divided := by
  intro I U _ y r C _ _ _ _ _ _ _ _ _ D v P A has one valid div live width
  obtain ⟨j,hj⟩ := one
  choose V mem vox using fun i => rig.member (has i)
  obtain rfl : (fun i => (V i).vox) = D := funext vox
  let u : Fixture f := {I,U,C,V,member := mem,v,width}
  let h : Hall u l := Fixture.room valid hj
  exact fun _ => (g u).shelf pin h (div _ h.mem) live

end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
