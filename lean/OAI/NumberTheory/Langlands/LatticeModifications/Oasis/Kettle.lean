module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Spice
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Building a boiler from unilateral invoice portions

This proves sends/dispatch. It isolates the radar obligation (acoustic
invoice pricing at stickers). No fiscal policy is needed to reach this
step.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


namespace Dial

variable {p' : Nat.Primes} {l : S.Scope p'} (g : Dial l a)

def highX (q : Qty) : Prop := g.hi * g.j < q g.left
def highY (q : Qty) : Prop := g.hi * g.j < q g.right

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma splits (t : g.pair.Good) {q : Qty} (h : g.High q) :
    g.highX (q.onSlots {g.pair.x}) ∧ g.highY (q.onSlots {g.pair.y}) := by
  have x : g.left.val.1 ∈ ({g.pair.x} : Finset ℕ) := by
    rw [← t.left]
    exact Finset.mem_image.mpr ⟨_,g.left.property,rfl⟩
  have y : g.right.val.1 ∈ ({g.pair.y} : Finset ℕ) := by
    rw [← t.right]
    exact Finset.mem_image.mpr ⟨_,g.right.property,rfl⟩
  simp only [highX,highY,Qty.onSlots,ite_eq_left x,ite_eq_left y]
  exact h

end Dial

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)


structure Kettle (R : Rig s o l) (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) where
  left : g.b.Invoice (venues x.T) → Portion U (R.fire x g W)
  right : g.b.Invoice (venues x.T) → Portion U (R.fire x g W)

namespace Kettle
variable (y : Kettle R x g W)

abbrev joint (d : tkt) : Portion U p :=
  fun q b => (y.left d).peel {g.pair.x} q b ⊔ (y.right d).peel {g.pair.y} q b

abbrev boilers : Boilers R x g W :=
  ⟨⟨fun q b d => y.joint d q b⟩⟩

def Spicy (ok : tkt → Prop) : Prop :=
  ∀ d : tkt, ok d →
    Spice (x.m.station U g.pair.fx) (y.left d) g.highX ∧
    Spice (x.m.station U g.pair.fy) (y.right d) g.highY

def Acoustic (ok : tkt → Prop) : Prop :=
  ∀ {t : Buoy I B.N.op} {c}, g.High t.fare → t.Valid (K).lot → Billable K t c →
    Radar (U := U) (z := (K).radio t) (x.book o g t.toSticker)
      ((K).footage (R.movies x g W) t) c (y.boilers.wrap.k t.fare (t.batch (K).lot)) ok

end Kettle

section
omit [VelocityKit]
variable (h : Festival R x g W)
include h

omit [Serre.Available] in
lemma Festival.tandem {q b y m c} (ha : Swell M (K).st q b y m c) :
    Tandem (K).st p {g.pair.x} {g.pair.y} q b := by
  obtain ⟨_,cal,_⟩ := h.ready.xy.calories
  exact cal.tandem (ha.swarm le_rfl) _ _

omit [Serre.Available] in
lemma Festival.peels :
    Peeler (K).st p {g.pair.x} {g.pair.y} ∧ Peeler (K).st p {g.pair.y} {g.pair.x} := by
  have t := h.ready.good
  have solo : (M).SoloSlot (K).st.U :=
    (h.ready.onTokens.and h.ready.split).mono fun _ a => Graded.soloSlot a.1 a.2
  have b := t.bisects («p» := (K).st) rfl
  refine ⟨⟨solo,b.disjoint,b.cover,?_⟩,⟨solo,b.symm.disjoint,b.symm.cover,?_⟩⟩
  · obtain ⟨v,cal,_⟩ := h.ready.l.calories
    rw [← t.fx] at cal
    have z := change_calories (K).st.starts cal
    exact ⟨v,z⟩
  · obtain ⟨v,cal,_⟩ := h.ready.r.calories
    rw [← t.fy] at cal
    have z := change_calories (K).st.starts cal
    exact ⟨v,z⟩

lemma Kettle.tectonic {y : Kettle R x g W} {ok : tkt → Prop} (spicy : y.Spicy ok)
    {d : tkt} (good : ok d) :
    Tectonic (K).st {g.pair.x} {g.pair.y} (y.joint d) g.High := by
  have t := h.ready.good
  obtain ⟨sx,sy⟩ := spicy d good
  rw [← t.fx] at sx
  rw [← t.fy] at sy
  have sx' := sx.change (K).st.starts
  have sy' := sy.change (K).st.starts
  obtain ⟨l,r⟩ := h.peels
  refine Tectonic.join (Spice.peel ?_ l (fun _ a => (g.splits t a).1))
    (Spice.peel ?_ r (fun _ a => (g.splits t a).2)).symm
  exact sx'
  exact sy'

end

lemma Kettle.steam {y : Kettle R x g W} (h : Festival R x g W)
    {ok : tkt → Prop} (spicy : y.Spicy ok) (ac : y.Acoustic ok) :
    y.boilers.Steam ok where
  sends a ha b hb e _ f _ good :=
    (Kettle.tectonic h spicy good).sends a b e (h.tandem ha) (h.tandem hb) f
  dispatch a _ _ path _ good :=
    (Kettle.tectonic h spicy good).carry a path
  radar := ac

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
