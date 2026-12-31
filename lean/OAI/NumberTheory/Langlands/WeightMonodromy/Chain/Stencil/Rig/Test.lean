module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Carrier

/-!
# Slit test

Preheat the two inputs and price an additional, slitted reading
on the monomial in lifted labels. No pad.

This file also records the preheat costs and supply of the shelf
(the level below the slit).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set Filter Topology Bose Tensor

set_option autoImplicit false

namespace Stencil.Rig

variable {J : Job} {P : Stencil J} (g : Rig P)

def foundation (s) := g.joint (g.body s)
def heater (s) := Lens.get (g.foundation s) (g.hot s)
def both (s u) := g.twin (g.body s) (g.sea s u)

/-- Cost allowance to preheat. -/
def freight (b s) := ∫ z, g.hot s z - g.load s 0 z ∂(beta b)
def totalFreight (b) := g.freight b J.left + g.freight b J.right

variable {s : Spot}

lemma load_near (hs : J.Fit s) {u} (hu : u ≤ J.H) :
    g.foundation s =ᶠ[𝓝 0] g.load s u :=
  g.joint_near (g.sea_in hs hu)

lemma hot_base (hs : J.Fit s) : g.foundation s ≤ g.hot s :=
  (g.joint_le (g.sea_in hs J.Hpos.le)).trans (g.load_le _)

lemma hot_near (hs : J.Fit s) : g.foundation s =ᶠ[𝓝 0] g.hot s := by
  filter_upwards [g.load_near hs (J.T_le.trans J.b_le)] with z hz
  exact le_antisymm (g.hot_base hs z) ((g.hot_le s z).trans_eq hz.symm)

variable {K F L : Type} [Field K] [Finite F]
  (b : ℝ) (v : F → K)

def stop (s u) (r : L → F) :=
  g.plate (g.body s) r * (g.both s u).sheet b (v ∘ r)

def warm (s) (r : L → F) :=
  g.plate (g.body s) r * (g.heater s).sheet b (v ∘ r)


def ports (u) (l r : L → F) :=
  g.stop b v J.left u l * g.stop b v J.right u r

/-- Hot inputs. -/
def payload (l r : L → F) :=
  g.warm b v J.left l * g.warm b v J.right r

def product (J : Job) (v : F → K) (l r : L → F) :=
  (v ∘ l) * (v ∘ r)^J.m

/-- The test, for m upgrading common to slit. -/
def trial (m : Lens Space) :=
  g.payload b v Prod.fst Prod.snd * m.sheet b (product J v Prod.fst Prod.snd)

variable {M : Type}

lemma pull_stop (j : M → L) (s u) (r) :
    pull j (g.stop b v s u r) = g.stop b v s u (r ∘ j) := by
  rw [stop,pull_mul,pull_plate,pull_lens]
  rfl

lemma pull_trial (m) (j : M → F × F) :
    pull j (g.trial b v m) =
      g.payload b v (Prod.fst ∘ j) (Prod.snd ∘ j) *
        m.sheet b (product J v (Prod.fst ∘ j) (Prod.snd ∘ j)) := by
  simp only [trial,payload,warm,pull_mul,pull_plate,pull_lens]
  rfl

variable [ChordAPI] {b v}

lemma both_upgrade (hs : J.Fit s) {u} (hu : u ≤ J.H) :
    (g.both s u).Upgrade (g.foundation s) (g.load s u) :=
  g.twin_upgrade (g.sea_in hs hu)

lemma heater_upgrade (hs : J.Fit s) :
    (g.heater s).Upgrade (g.foundation s) (g.hot s) := by
  obtain ⟨_,_,h,-⟩ := ChordAPI.chord (g.pl_hot hs) (g.pl_hot hs)
    (g.hot_base hs) le_rfl (g.hot_near hs) .rfl
  exact Lens.upgrade_get ⟨_,h⟩


variable {p : Price Space K} {τ : Tariff K}

section

variable {w : Back Space K (L → K)}
  (H : ReadLaw p τ b w) (hv : ∀ t, τ.charge (v t) ≤ 0)
include H hv

lemma warm_bill (hs : J.Fit s) (r) (x) :
    bill p w (g.warm b v s r * x) ≤ bill p w (g.stop b v s 0 r * x) + g.freight b s := by
  have old := g.both_upgrade hs J.Hpos.le
  have rd := H.upgrade_read old (g.plate_read H hv _ r)
  have pay := H.upgrade_pay (narrow (g.heater_upgrade hs) old.le (g.load_le _)) rd x
  apply le_trans _ pay
  exact (((H.upgrade_del old _).del_right _).mul_right _).mul_right x |>.le

lemma payload_bill (l r x) :
    bill p w (g.payload b v l r * x) ≤
      bill p w (g.ports b v 0 l r * x) + g.totalFreight b := by
  rw [payload, ports,totalFreight,EReal.coe_add,← add_assoc,
    mul_comm (g.warm b v J.left l), mul_assoc,mul_assoc]
  apply (g.warm_bill H hv J.leaf_right.toFit r _).trans
  rw [mul_left_comm]
  exact add_le_add (g.warm_bill H hv J.leaf_left.toFit l _) le_rfl

end

omit [ChordAPI] in
lemma map_lens {A A' : Type} [CommRing A] [CommRing A'] [Algebra K A] [Algebra K A']
    (φ : A →ₐ[K] A') (m : Lens Space) (y) :
    (m.sheet b y).map φ = m.sheet b (φ y) :=
  m.map_sheet b y φ.toRingHom


section

variable {A : Type} [CommRing A] [Algebra K A]
  {w : Back Space K A}
  (H : ReadLaw p τ b w)
  (hv : ∀ t, τ.charge (v t) ≤ 0)
  (φ : (L → K) →ₐ[K] A)

def repeatOn (J : Job) (l r : A) (i : J.Factor) := i.elim l (fun _ => r)

omit [ChordAPI] in
lemma repeat_prod (l r : A) : ∏ i, repeatOn J l r i = l * r^J.m := by
  rw [Fintype.prod_option]
  simp [repeatOn]

include H hv

lemma mapped_warm (hs : J.Fit s) (r) :
    Reads p b w ((g.warm b v s r).map φ) (φ (v ∘ r)) (g.hot s) := by
  rw [warm,Sheet.map_mul_hom,map_lens]
  exact H.upgrade_read (g.heater_upgrade hs) (g.mapped_plate H φ hv _ r)

lemma mapped_product (l r) :
    Reads p b w ((g.payload b v l r).map φ) (φ (product J v l r)) g.shelf := by
  rw [payload,Sheet.map_mul_hom,product,map_mul,map_pow, ← repeat_prod]
  refine H.prod ?_ g.pl_shelf g.supply_shelf
  rintro (_|i)
  · exact (g.mapped_warm H hv φ J.leaf_left.toFit l).right _
  · exact (g.mapped_warm H hv φ J.leaf_right.toFit r).left _

end

lemma read_product {w : Back Space K (L → K)} (H : ReadLaw p τ b w)
    (hv : ∀ t, τ.charge (v t) ≤ 0) (l r) :
    Reads p b w (g.payload b v l r) (product J v l r) g.shelf := by
  simpa using g.mapped_product H hv (AlgHom.id K _) l r

/-- Cost allowance for topping back up from slit to roof. -/
def restore (b) := ∫ z, g.roof z - g.slit z ∂(beta b)

lemma roof_upgrade : (g.twin g.base g.sky).Upgrade g.common g.roof :=
  g.joint_base ▸ g.twin_upgrade g.sky_in

lemma topup {A : Type} [CommRing A] [Algebra K A] {w : Back Space K A}
    (H : ReadLaw p τ b w) {x} {y : A} (hy : Reads p b w x y g.common)
    {n : Lens Space} (hn : n.Upgrade g.common g.slit) :
    bill p w (x * (g.twin g.base g.sky).sheet b y) ≤
      bill p w (x * n.sheet b y) + g.restore b := by
  apply le_trans _ (H.upgrade_pay (narrow g.roof_upgrade g.common_slit g.slit_le)
    (H.upgrade_read hn hy)).le
  exact (((H.upgrade_del hn _).del_right _).mul_right _).le

end Stencil.Rig
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
