module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
import OAI.NumberTheory.Langlands.LatticeModifications.PointCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Plumage
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Unclip
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.WingTable

/-!
# Passive mesh rates on a whole word

Thickening each pose by a product of independent archimedean offset meshes,
we gain (through *every* window width) the word surcharge. Cf. the
one-slot calculation of `Seed.Flown` which thickens a port at
the non-leading badges.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open Filter FieldSetup ArchGrid Terrain Seed
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
  {I : Type} {o : Beacon B I} {l : S.Scope o.p} {w : Fleet B.rates o.p}
  {y : ℕ → S.QuakeShape} {U : UFrame I}
  {r : Station I l y} {A : Badges}

private def row (i : I) (P : r.poses A i) (a : A) (g : Offset S.n F) :=
  let q := P.pair ⟨a.val.slot, Finset.mem_image_of_mem _ a.2⟩
  (o.vox i).chip (r.x a) ⊤
    (((q.site ((r.s i).side a.val.col)).offset g).songs ((r.s i).color a.val.col) (r.micro i a)) 0

private structure Feeler (i : I) (P : r.poses A i) (a : A)
    (k δ : ℝ) where
  tray : Finset (Offset S.n F)
  inside : ∀ g ∈ tray, g ∈ (S.chartAt (r.x a).style).cube ((r.x a).side (r.micro i a))
  cost : tray.card * (r.micro i a).mass ≤ k * B.gears.cost (r.x a) (r.micro i a)
  fill : Fills (fun g : tray => row i P a g) ((1-δ) * B.gears.cost (r.x a) (r.micro i a))

omit [GenericKit] [VelocityKit] in
private lemma self_attach {ι : Type*} {V : Type*} [SemilatticeSup V] [OrderBot V]
    (s : Finset ι) (x : ι → V) : s.sup x ≤ (Finset.univ.sup fun a : s => x a.val) :=
  Finset.sup_le fun a h => Finset.le_sup (f := fun a : s => x a.val) (Finset.mem_univ ⟨a,h⟩)

private lemma feel (hf : w.Flaps l) {W : Badges} (hr : r.Valid U W) (sub : A ⊆ W)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {c | Ordered o.p Y s c})
    (hw : ∀ i, w.has (o.vox i)) (hg : w.gears S.chassis = B.gears)
    (a : A) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k > 0, ∀ᶠ i in U.f, ∀ P : r.poses A i, P.Tier n →
      Nonempty (Feeler i P a k δ) := by
  obtain ⟨k,hk,h⟩ := hf (r.x a) δ hδ
  rw [hg] at h
  let c := a.val.col
  let C := ‖r.s0.color c‖ + 1
  have ha := sub a.2
  have tc := hr.s.color a ha
  have eo := tc.eventually ((open_ (y a.val.slot) (r.s0.side c)).mem_nhds (hr.strict a ha))
  have tm : Tendsto (fun i => r.micro i a) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr (hr.flight.big a ha)
  refine ⟨k,hk,?_⟩
  filter_upwards [tm.eventually (h n C),eo,hr.s.side a ha,
    tc.norm.eventually (ge_mem_nhds (lt_add_one _))] with i hi ho hs hC P hP
  obtain ⟨tray, hin, hsize, h⟩ := hi _ (Port.chip_side (r.x a) _)
  change (r.s i).side c = r.s0.side c at hs
  rw [← hs] at ho
  have hflap := h (o.vox i) (hw i) _ (hP ⟨_, Finset.mem_image_of_mem _ a.2⟩)
    ((r.s i).side c) ((r.s i).color c) (subset_closure ho) hC 0 (by simp [C]; positivity)
  refine ⟨tray,hin,?_,?_⟩
  · rw [← factor_cost,mul_comm _ (factor ..),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsize (Micro.mass_pos _).le
  intro H hH
  have hit := hflap.chip ⊤ rfl hH
  simp only [TrimBits.quota, TrimBits.top_rank,neg_zero,Real.exp_zero,ite_self,mul_one] at hit
  rw [← factor_cost,mul_comm _ (factor ..),← mul_assoc _ (factor ..)]
  exact hit.trans (rk_mono (self_attach _ _))

section
variable (i : I) (P : r.poses A i) {k : A → ℝ} {δ : ℝ}
  (Ff : ∀ a : A, Feeler i P a (k a) δ)

private abbrev Entries := ∀ a : A, (Ff a).tray

private def cover (j : Entries i P Ff) : r.poses A i where
  pair := P.pair
  offset b := if h : b ∈ A then (j ⟨_,h⟩).1 else 1

private lemma safe {n} (h : P.Tier n) (j) :
    (cover i P Ff j).pair = P.pair ∧ r.Allows A n i (cover i P Ff j) := by
  refine ⟨rfl, h, fun b hb => ?_⟩
  dsimp only [cover]
  rw [dite_eq_left hb]
  exact (Ff ⟨_,hb⟩).inside _ (j ⟨_,hb⟩).property

variable (zero : (r.s i).score = 0)
include zero

private lemma price :
    Fintype.card (Entries i P Ff) * (capX o r A).mass i ≤
      (∏ a, k a) * B.surchargeX r.x A (r.micro i) := by
  let m := r.micro i
  have em : (capX o r A).mass i = A.mass m := o.mass_eq r i zero A
  unfold Entries
  simp only [em, Badges.mass, Backdrop.surchargeX, Fintype.card_pi, Fintype.card_coe,
    Nat.cast_prod]
  rw [← Finset.prod_attach A (fun a => (m a).mass),
    ← Finset.prod_attach A (fun a => B.gears.cost (r.x a) (m a))]
  change (∏ a : A, ((Ff a).tray.card : ℝ)) * (∏ a : A, (m a).mass) ≤
    (∏ a, k a) * ∏ a : A, B.gears.cost (r.x a) (m a)
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a _ => (Ff a).cost)

private lemma woven (j) :
    (capX o r A).cut i (cover i P Ff j) =
      (o.vox i).weave.weave (r.hooks B.rates ⊤ A i)
        (fun a => row i P a (j a).val) := by
  refine (r.cut_chip ⊤ A i _ _).trans (congrArg _ (funext fun a => ?_))
  unfold Station.joints Venue.Pose.songs Venue.Pose.site
  dsimp only [cover]
  rw [dite_eq_left a.2, zero]
  rfl

private lemma plump (hr : len (FG (o.C i)) ((o.out i).rep.fiber.wire B.K.unit) = 1) (hδ : δ < 1) :
    Fills (fun j => (capX o r A).cut i (cover i P Ff j))
      ((∏ _a : A, (1-δ)) * B.surchargeX r.x A (r.micro i)) := by
  let m := r.micro i
  have e : B.surchargeX r.x A (r.micro i) = ∏ a : A, B.gears.cost (r.x a) (m a) :=
    (Finset.prod_attach ..).symm
  rw [e,← Finset.prod_mul_distrib]
  simp_rw [woven i P Ff zero]
  exact weave_fills (o.out i).rep hr (r.hooks B.rates ⊤ A i)
    (fun a (g : (Ff a).tray) => row i P a g.val) _
    (fun a => (Ff a).fill) (fun a => mul_pos (sub_pos.mpr hδ) (B.gears.cost_pos ..))

end

/-- The station may be valid only at a larger word (fastest-chip conditions!).
In that case we can still fill poses with passive surcharge on the subword. -/
public lemma plumage_of_flaps (hf : w.Flaps l)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {c | Ordered o.p Y s c})
    (hw : ∀ i, w.has (o.vox i)) (hg : w.gears S.chassis = B.gears)
    (hr : ∀ i, len (FG (o.C i)) ((o.out i).rep.fiber.wire B.K.unit) = 1)
    (zero : ∀ i, (r.s i).score = 0) {W : Badges} (hv : r.Valid U W) (sub : A ⊆ W) :
    o.Plumage r U A := by
  classical
  unfold Plumage
  intro c n ε hε _
  have cc : Continuous (fun δ : ℝ => ∏ _a : A, (1-δ)) := by fun_prop
  obtain ⟨δ,⟨hδ,hδ'⟩,trim⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (show (0:ℝ) < 1 from zero_lt_one))).and (cc.continuousWithinAt.eventually
      (le_mem_nhds (show 1-ε < _ by simp [hε])))).exists
  choose k hk e using fun a => feel hf hv sub open_ hw hg a n hδ
  refine ⟨_, Finset.prod_pos (s := Finset.univ) (fun a _ => hk a), ?_⟩
  filter_upwards [eventually_all.mpr e] with i hi P hP
  let Ff a := (hi a P hP).some
  let f : _ → r.poses A i := cover i P Ff
  refine ⟨Finset.univ.image f, fun Q hQ => ?_,?_,?_⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hQ
    exact safe i P Ff hP j
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (c.mass_pos i).le) (price i P Ff (zero i))
    exact_mod_cast Finset.card_image_le.trans (Finset.card_univ).le
  · intro H hH
    rw [Finset.sup_image]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right trim
      (B.surchargeX_pos ..).le) hH.le).trans (plump i P Ff (zero i) (hr i) hδ' H hH)

public lemma feathers_of_flaps (hf : w.Flaps l)
    (open_ : ∀ (Y : S.QuakeShape) s, IsOpen {c | Ordered o.p Y s c})
    (hw : ∀ i, w.has (o.vox i)) (hg : w.gears S.chassis = B.gears)
    (hr : ∀ i, len (FG (o.C i)) ((o.out i).rep.fiber.wire B.K.unit) = 1) : o.Feathers l := by
  intro _ _ _ _ _ _ _ _ hv
  exact plumage_of_flaps hf open_ hw hg hr (fun _ => rfl) hv (Finset.Subset.refl _)

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

/-!
# Fleet groundwork for point jobs

Fleet box office, passive and reading axioms supply the common upper roof
independent of the payment, and the passive-fill budget.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

open Terrain FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {I : Type} (o : Beacon B I)

structure Eaves (l : S.Scope o.p) (w : Fleet B.rates o.p) : Prop where
  gears : w.gears S.chassis = B.gears
  member (i) : w.Member (o.out i).flautist
  issues : ∃ tent t, Fleet.Issues.{0} w l tent t
  ahead : ∀ q : l.Quake, q.Ahead
  ordered : ∀ (Y : S.QuakeShape) s, IsOpen {c | Ordered o.p Y s c}
  flaps : w.Flaps l
  projects (i) : Transverse.Strong (o.out i).sys.mass

namespace Eaves

open CategoryTheory.Langlands

variable {o} [∀ i, StarTensor (o.C i)] [∀ i, WindowTensor (o.C i)] {l : S.Scope o.p} {w : Fleet B.rates o.p}
  (H : o.Eaves l w)
include H

variable {y : ℕ → S.QuakeShape} {U : UFrame I} [U.CI]
  {T : I → Terrain l y} {t : Terrain l y} {z : I → Badge → ℕ} {A : Badges}

lemma license (r : Station I l y) {v : Viewport U} (hv : v.Macro) :
    ∃ tent t, (r.counter (fun i => (o.out i).flautist) B.gears ⊤ v).License ⊤ tent t := by
  obtain ⟨tent,t,h⟩ := H.issues
  rw [← H.gears]
  exact ⟨_,_,h _ _ v H.member hv ⊤⟩

section
variable {r : Station I l y}

lemma validX (h : r.Valid U A) : (capX o r A).Valid U :=
  let ⟨_,_,e⟩ := H.license r (v := .one U) ⟨1,one_pos,.of_forall fun _ => le_rfl⟩
  e.valid h

lemma roofX {k : ℕ} {f : Fleck r.v k} {x} {v : Viewport U}
    (h : r.Valid U A)
    (ord : (y k).Ordinary) (sl : A.slots = {k})
    (nw : S.clock.Native o.p ((y k).order false) f.blot.w)
    (hf : f.FirstLight U x) (hv : v.Macro) :
    (leaseX o r A f).Roof (H.validX h) v := by
  obtain ⟨_,_,e⟩ := H.license r hv
  exact Station.roof h.flight (fun _ => H.ahead _) hf ord sl nw (e.upper h)

end

lemma valid (h : (land T t z).Valid U A) : (cap o T t z A).Valid U :=
  H.validX h

lemma roof {k : ℕ} {f : Fleck (fun i => (T i).venue) k} {x} {v : Viewport U}
    (h : (land T t z).Valid U A)
    (ord : (y k).Ordinary) (sl : A.slots = {k})
    (nw : S.clock.Native o.p ((y k).order false) f.blot.w)
    (hf : f.FirstLight U x) (hv : v.Macro) :
    (lease o T t z A f).Roof (H.valid h) v :=
  H.roofX h ord sl nw hf hv

lemma bright {D : Daylight S}
    (shallow : ∀ {y : ℕ → S.QuakeShape} {U : UFrame I} {T : I → Terrain l y}
      {t z A k} {f : Fleck (fun i => (T i).venue) k} {a j} [U.CI]
      (m : D.Morn U T t z A f a), Fits A.face t → j ∈ Set.Ioo 0 a →
      ∃ (v : Viewport U), v.width = 1 ∧ ∃ d > 0,
        (lease o T t z A f).Paid (H.valid m.valid) v d j) :
    o.Bright l D where
  feathers := feathers_of_flaps H.flaps H.ordered (fun i => (H.member i).has) H.gears
    (fun i => (H.member i).vocal.length _)
  valid := H.valid
  roof := H.roof
  shallow := shallow
  projects := H.projects

end Eaves
end OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon
