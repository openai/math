module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Solo
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Bill
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Satellite sensor

Comparing the change of inner-well colength over depths b to 2b against
the outer over 0 to b. Gives a pulse with inverse image of the inner below
depth b; can be required to pay the outer **literally** (lift use).
Alternatively with no prescribed parameter, the same pulse works for all
wells in all rays that certify a sufficient mass at this rate (gate use).
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable {Z M : Type} {g : Country Z M}

/-- A pulse with powered batteries. -/
structure Sensor (Y : Cord d) (s : ℝ) where
  pulse : GatePulse Y
  power : Powered Y s pulse.D pulse.E
  pos : 0 < s

namespace Sensor
variable {Y : Cord d} {s : ℝ} (q : Sensor Y s)

abbrev D := q.pulse.D
abbrev E := q.pulse.E
abbrev val := q.pulse.val

variable [Rich Y]

-- `abbrev` risks defeq pending instance synthesis.
instance : Rich q.D := rich_bat (clear Y) q.power.battery
instance : Rich q.E := powered_rich q.power q.pos

def eye := reach q.D (Y*q.E) q.val q.pos (base q.power (up Y) q.pos)

def Spots (m : Patch Y) (b : ℝ) : Prop :=
  q.eye.pre (wall q.E m) ≤ lag b ⊤

end Sensor

variable {Y : Cord d} [Rich Y]
variable (R : Country.Ray Z) (u : ℝ) (i : R.I)

def cover_fee := R.L • (R.outer i).shape
def core_fee := badge (R.w u) (R.inner i).region

variable {R u} {y s : ℝ} {p : Tariff Z Y}

theorem Sensor.spots {q : Sensor Y s} {S : Y.Cut}
    (hq : Single q.pulse S s) (hp : p.Satellite g y)
    {Ω : M} {δ x v l H} (shine : g.Shines R Ω δ x v y l u s H)
    (hl : 0 < l) (big : buy p (cover_fee R i) ≤ post Y S) :
    q.Spots (buy p (core_fee R u i)) R.b := by
  have b := shine.b_pos
  have t := shine.t_pos
  have D := shine.D_pos
  have L := hl.trans shine.L_in.1
  have un := L.trans shine.L_in.2
  have w := shine.w_low
  have small : R.b ≤ u * R.t := le_trans (show R.b ≤ 2*R.b by linarith) w
  have small' : R.b ≤ R.L * R.D := small.trans (shine.w_high.trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ hl.le) D.le))
  apply hq.ripens b q.pos
  dsimp only
  apply lt_of_lt_of_le _ (layer b.le _ _)
  apply lt_of_lt_of_le _ (sub_le_sub le_rfl
    (upper_toll (sup_le_sup big le_rfl) _))
  rw [core_fee,Country.Ray.w,cover_fee,
    well_card hp (shine.outer i) D.le ⟨L.le,le_rfl⟩,
    balance hp (shine.inner i) t (add_nonneg b.le b.le) (by rwa [←two_mul]),
    balance hp (shine.inner i) t b.le small,
    balance hp (shine.outer i) D b.le small']
  rw [←two_mul, ←map_sub, ←map_sub, Desk.bill,Bud.bill_lt]
  have hi := volume_rise (shine.inner i) t (sub_nonneg.mpr ((div_le_iff₀ t).mpr
      (show 2 * R.b ≤ u * R.t from w)))
    (sub_nonneg.mpr ((div_le_iff₀ t).mpr small)) (b := R.b) (by ring)
  have ho := volume_rise (shine.outer i) D L.le
    (sub_nonneg.mpr ((div_le_iff₀ D).mpr small')) (b := -R.b) (by ring)
  linarith only [hi,ho,mul_lt_mul_of_pos_right (shine.mass i) b]

theorem sensor [SemiRotorKit.{0,0}] (hs : 0 < s) (S : Y.Cut) :
    ∃ q : Sensor Y s, Single q.pulse S s := by
  obtain ⟨q,hq⟩ := single (clear Y) (up Y) S hs
  exact ⟨⟨q,hq.toPowered,hs⟩,hq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Sensor

open CategoryTheory.Langlands
open Filter Palet Gadget
open scoped Ac

section
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X D Y E : N}

private theorem corner (f : Mor D (Y ⊗ₒ E)) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hw : d+c ≤ G.W) {A : G.c.Cut X} {B : G.c.Cut Y}
    (a : G.slice c X ≤ A) (b : G.slice d Y ≤ B) :
    G.rect A ⊤ ⊓ G.c.comap (X ◁ₐ f ≫ₐ (tAssoc ..).inv) (G.rect (G.rect A B) ⊤) ≤
      G.rect A (G.c.comap f (G.rect B ⊤)) := by
  have r : G.slice d _ ≤ G.rect B (⊤ : G.c.Cut E) := by
    apply le_trans _ (G.rect_mono b le_rfl)
    rw [← Gadget.postpone_top, ← Gadget.postpone_top,shift_rect,rect_top_top]
  apply (G.c.map_iso_le (tBraid X D).hom_isIso).mp
  rw [(G.braid ..).eq]
  have e := G.rect_inf_comap hd hc hw le_top a f r
  rw [top_inf_eq] at e
  rw [e]
  apply le_inf
  · exact (G.c.map_mono _ inf_le_left).trans_eq (G.braid ..).eq
  · rw [←map_le,←Palet.map_seq]
    have i : (tBraid X D).hom ≫ₐ f ▷ₐ X =
        (X ◁ₐ f ≫ₐ (tAssoc ..).inv) ≫ₐ (tAssoc ..).hom ≫ₐ (tBraid ..).hom := by strings
    rw [i,Palet.map_seq]
    apply le_trans _ ((G.assoc A B ⊤).seq (G.braid ..)).eq.le
    apply G.c.map_mono
    rw [map_le]
    exact inf_le_right

end

variable {I : Type} {d : Desk I} {Y : Cord d} [Rich Y] {s : ℝ}
    (q : Sensor Y s) (X : Cord d)

def lens := reach (X*q.D) (X*Y*q.E) (q.pulse.plug X) q.pos
  (ratio q.power (up Y) q.pos (compatible X Y))

variable {X} [Rich X]

theorem retina {m : Patch Y} {b} (spot : q.Spots m b) (hm : Thick m)
    {a : Patch X} (ha : Thick a) :
    wall q.D a ⊓ (q.lens X).pre (wall q.E (box a m)) ≤ lag b (wall q.D a) := by
  calc
    _ ≤ box a (q.eye.pre (wall q.E m)) := by
      obtain ⟨A,rfl,c,hc,a⟩ := ha.rep
      obtain ⟨M,rfl,t,ht,m⟩ := hm.rep
      apply below
      filter_upwards [(clear X).pos, (clear X).deep (t+c)] with i hi hi'
      rw [mul_add] at hi'
      exact corner (d.g i) (q.val i) (mul_nonneg hi.le hc) (mul_nonneg hi.le ht) hi' (a i) (m i)
    _ ≤ _ := by
      unfold wall
      rw [←box_lag]
      exact box_le le_rfl spot

omit [Rich Y] [Rich X] in
theorem raw_send (A : X.Cut) (M : Y.Cut)
    (h : q.D.send _ q.val ⊤ ≤ Y.frame q.E M) :
    (X*q.D).send _ (q.pulse.plug X) (X.frame q.D A) ≤
      (X*Y).frame q.E (X.rect Y A M) := by
  intro i
  apply le_trans _ ((d.g i).assoc (A i) (M i) ⊤).inv.eq.le
  change (d.c i).map (_ ◁ₐ _ ≫ₐ _) ((d.g i).rect _ _) ≤ _
  rw [Palet.map_seq,map_rect,map_aid]
  exact (d.c i).map_mono _ ((d.g i).rect_mono le_rfl (h i))

theorem send (a : Patch X) :
    (q.lens X).push (wall q.D a) ≤ wall q.E (wall Y a) := by
  obtain ⟨A,rfl⟩ := present X a
  apply post_mono _ (q.raw_send A ⊤ _)
  intro i
  exact le_trans le_top (d.g i).rect_top_top.ge

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Sensor
