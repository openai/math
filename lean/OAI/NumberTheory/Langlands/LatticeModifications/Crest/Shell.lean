module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Sound.Tube
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Sees
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Price
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Register.Fiscal
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost

/-!
# Shell

One link test on the spire. A generic coupon has an epoch sales test:
its tube of height W is absorbed by pressure on the link inlet.
Transfer to a Gear capture assertion at fixed width W, using Epic.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open CategoryTheory.Langlands

open Filter Mirror
open scoped Ac _root_.Topology

variable {I : Type} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N}
  [GenericKit.{0}] [Serre.Available.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

open Epic

section

variable {sites : I → Type}
  {c : Capsule C sites}

abbrev Coupons (c : Capsule C sites) :=
  ∀ i, Sb (gen _ (c.bundle i))

def shade (m : Shipment g B c) (x : Coupons c) (W : ℝ) : Plate g B :=
  fun i => (m.label i).red (x i) ⊔ Depths.D W _

open Shipment

private lemma shade_captures (m : Shipment g B c)
    {x : Coupons c} {W : ℝ} {v : Viewport U}
    (one : ∀ i, v.width i = 1)
    (pad : ∀ i, (g i).c.W ≤ v.W i)
    (fit : ∀ᶠ i in U.f, W ≤ (g i).c.W)
    (rate : ∃ t, (c.sound v).Rate x t) :
    m.Captures v ((c.sound v).tube v.W x W) (shade m x W) := by
  obtain ⟨t,r⟩ := rate
  refine ⟨fun i => genTail (g i).c.W W (x i), (r.shows ..).congr ?_, ?_⟩
  · filter_upwards [fit] with i hi
    change genTail _ (v.width i * W) _ = (slit c v g i).push _
    rw [one, one_mul, slit, dite_eq_left (pad i), genTail_up hi]
  · exact .of_forall fun i => (m.label i).sp_tail ..

end

private def pad (g : I → Gear) (U : UFrame I) [U.CI] : Viewport U where
  width _ := 1
  width_pos _ := one_pos
  W i := max ((Viewport.one U).W i) (g i).c.W
  W_pos i := lt_max_of_lt_left ((Viewport.one U).W_pos i)
  wide H := ((Viewport.one U).wide H).mono fun _ h => h.trans (le_max_left ..)

variable {r : Station I l y} {s : Spire l} {A : Badges}
  {Ω : Worth.Mask S} {j t W : ℝ}

section
omit [GenericKit] [Serre.Available]
open Classical FieldSetup.Scope.Quake

lemma link_price {v : Venue l y} (h : s.Stays v) {Z : Finset ℕ} (e : Z = s.slots)
    (a : v.Pose Z) :
    Worth.link s Ω j t (h.both e a) =
      if a.Linked s.x s.y s.w t Ω then j*t else 0 := by
  subst Z
  unfold Worth.link
  rw [h.linked_iff, h.both_slots]
  simp only [Pair.link_iff, ← and_assoc, exists_and_right, Spire.Gateway]
  congr 1

private def tax (s : Spire l) (Ω : Worth.Mask S) (j t : ℝ) (x : U.Sky (r.poses A)) : ℝ :=
  if x ∈ U.sees (r.cables A s.x s.y s.w (fun _ => t) Ω) then j*t else 0

private lemma charges (h : ∀ i, s.Stays (r.v i)) (e : A.slots = s.slots) :
    (r.store A (fun i => (h i).both e)).Charges (Worth.link s Ω j t) (tax s Ω j t (U := U)) := by
  intro x _
  unfold tax
  apply tendsto_const_nhds.congr'
  split
  next hx =>
    have hx : ∀ᶠ a in x.f, Venue.Pose.Linked a.2 s.x s.y s.w t Ω := hx
    filter_upwards [hx] with a ha
    exact ((link_price (h a.fst) e a.snd).trans (ite_eq_left ha)).symm
  next hx =>
    have hx : ∀ᶠ a in x.f, ¬ Venue.Pose.Linked a.2 s.x s.y s.w t Ω :=
      Ultrafilter.compl_mem_iff_notMem.mpr hx
    filter_upwards [hx] with a ha
    exact ((link_price (h a.fst) e a.snd).trans (ite_eq_right ha)).symm
end

variable {c : Capsule C (r.poses A)} {x : Coupons c}

structure Test (s : Spire l) (U : UFrame I) (x : Coupons c)
    (Ω : Worth.Mask S) (j t W : ℝ) : Prop where
  valid : c.Valid U
  rate (v : Viewport U) : (∀ i, v.width i = 1) → ∃ r, (c.sound v).Rate x r
  tube (v : Viewport U) (one : ∀ i, v.width i = 1) {L} :
    (c.book valid v).book.surface.Covers L
      (r.inlet A v (r.Home U A) s.x s.y s.w t Ω) (fun _ => j*t) →
    (c.sound v).tube v.W x W ≤ L

abbrev dock (h : ∀ i, s.Stays (r.v i)) (e : A.slots = s.slots) (m : Shipment g B c) (U : UFrame I) :=
  m.crate (r.store A (fun i => (h i).both e)) U

lemma Test.below_shade (h : ∀ i, s.Stays (r.v i)) (e : A.slots = s.slots)
    (m : Shipment g B c) (hp : (dock h e m U).Healthy)
    (room : (dock h e m U).Room (Worth.link s Ω j t)) {E : Plate g B}
    (pays : (dock h e m U).Pays (Worth.link s Ω j t) E)
    (fit : ∀ᶠ i in U.f, W ≤ (g i).c.W) (test : Test s U x Ω j t W) :
    (dock h e m U).Below E (shade m x W) := by
  have := hp.ci
  let v := pad g U
  have one (i) : v.width i = 1 := rfl
  have pad (i) : (g i).c.W ≤ v.W i := le_max_right ..
  have fits : (r.store A (fun i => (h i).both e)).Fits g v :=
    .of_forall fun i => ⟨pad i, rfl⟩
  obtain ⟨L,F,forms,full,cap⟩ := Shipment.sees fits test.valid hp room (charges h e)
  have tle : (c.sound v).tube v.W x W ≤ L := by
    apply test.tube v one
    intro z hz
    have st : tax s Ω j t z = j*t := by
      apply ite_eq_left
      have u : (fun i => v.width i * t) = fun _ => t := by ext i; rw [one,one_mul]
      rw [← u]
      exact hz.2
    rw [← st]
    exact forms.covers z hz.1
  apply (full.spans E pays).trans
  have l := (shade_captures m one pad fit (test.rate v one)).gap cap fits
  rw [gap_eq_zero.mpr tle] at l
  exact l

open Custodian

section

variable {K : LabelKit} {R : RateAtlas K}

section
variable {C₀ : Ac.{0}} [Abel C₀] [TauDepth C₀] [Measured C₀] [LengthComplete C₀]
  {D : Vox R p C₀} {g₀ : Gear} {b : Book g₀.N Badge} {z : Badge → ℕ}
  (k : Spark S D z g₀ b) (w : Terrain l y) (q : Fuel) (A : Badges)

/-- Fiscal gap (coin plateau charge not stamped onto that generic coupon),
in physical units. -/
def frost
    (x : Sb (gen C₀ (D.parcel S (A.withZoom z))))
    (W : ℝ) (E : g₀.c.Cut (b.v A)) : ℝ :=
  gap (g₀.c.comap (k.send A) E) ((k.stamp A).red x ⊔ Depths.D W _) /
    ((k.stamp A).factor * w.unit q.gears (A.withZoom z))

omit [Serre.Available] in
lemma frost_nn (x W E) : 0 ≤ frost k w q A x W E :=
  div_nonneg (gap_nonneg ..) (mul_pos (k.stamp A).pos (Terrain.unit_pos ..)).le

end

variable {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {b : Books g}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i)) (w : Terrain l y) (q : Fuel)
  (h : s.Stays w.venue) (e : A.slots = s.slots)

abbrev vault (U : UFrame I) :=
  Spark.reg k U (fun _ => w) q A (fun _ => h.both e)

lemma frost_succession
    {L : Shelves g} {c₀}
    {x : Coupons ((Terrain.land (fun _ => w) w z).capsule D q.gears ⊤ A)}
    (fisc : (vault k w q h e U).Fiscal c₀)
    (sal : ∀ i {X} (E : (g i).c.Cut X), (L i).sal E)
    (nonneg : 0 ≤ j*t)
    (fit : ∀ᶠ i in U.f, j*t ≤ (g i).c.W ∧ W ≤ (g i).c.W)
    (test : Test s U x Ω j t W) :
    Tendsto (fun i => frost (k i) w q A (x i) W
      ((vault k w q h e U).sticker L (Worth.link s Ω j t) i)) U.f (𝓝 0) := by
  let m := Spark.ship k (fun _ => w) w q A
  let b := vault k w q h e U
  have dock_eq : dock (fun _ => h) e m U = b.crate :=
    Spark.ship_crate ..
  have print : b.Printable L :=
    fisc.printable (.of_forall fun i _ => sal i _) (.of_forall fun i _ => sal i _)
  have room : b.crate.Room (Worth.link s Ω j t) := by
    have ij (a) : Worth.link s Ω j t a ∈ Set.Icc 0 (j*t) := by
      unfold Worth.link
      split
      · exact ⟨nonneg, le_rfl⟩
      · exact ⟨le_rfl, nonneg⟩
    refine ⟨fun a => (ij a).1, _, ⟨nonneg,?_⟩, fun a => (ij a).2⟩
    filter_upwards [fit] with i hi
    simpa only [show (b.crate.stall i).width = 1 from rfl, one_mul] using hi.1
  let u := b.pre (b.sticker L (Worth.link s Ω j t))
  have pays : b.crate.Pays _ u := (print.full room).pays
  have health : b.crate.Healthy := fisc.special.healthy
  have below : b.crate.Below u (shade m x W) := by
    rw [← dock_eq] at health room pays ⊢
    exact test.below_shade _ _ _ health room pays (fit.mono fun _ hi => hi.2)
  refine Tendsto.congr' (f₁ := fun i => gap (u i) (shade m x W i) / b.crate.cash i)
    (.of_forall fun i => ?_) below
  have ci : b.crate.cash i =
      1 * (((k i).stamp A).factor * w.unit q.gears (A.withZoom (z i))) := rfl
  dsimp only
  rw [ci, one_mul]
  rfl

end

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
