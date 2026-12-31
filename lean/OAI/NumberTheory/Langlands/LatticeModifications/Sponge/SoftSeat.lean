module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Stock.RankArmor
public import OAI.NumberTheory.Langlands.GateBound
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.TightArmor
public import OAI.NumberTheory.Langlands.Stock.Step
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub
import OAI.NumberTheory.Langlands.TensorPP.PPActive
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.CleanPad
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Stock.Step.TightStep
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# The physical gate, in the arithmetic coefficient category

Given the rectangle estimate on small lamps of tight rank stock, we
pass it to the step stock. In this form the estimate survives active
swivels; it also implies the arbitrarily padded passive rectangle estimate.
See end of file for usage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

/-!
Active-cylinder version of the bound
-/

section
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {S : Store} {W : Stock A S}
variable {X Y X' Y' : A} {s r : ℝ}

/-- A shortage bound in one active kit, using no year quantifiers and no padding. -/
def Spring (W : Stock A S) (K : Sb (W.F (X ⊗ₒ Y))) (s r : ℝ) : Prop :=
  ∀ U : Sb (W.F X), s * rk U ≤ gap (W.port.cyl Y U) K + r

theorem Spring.trim {K L : Sb (W.F (X ⊗ₒ Y))}
    (bd : Spring W K s r) (le : L ≤ K) : Spring W L s r :=
  fun U => (bd U).trans (add_le_add (gap_anti_right le _) le_rfl)

lemma cylinder_range (f : Mor (W.F X) (W.F X')) (Y : A) :
    W.port.cyl Y f.range = (W.A.wr f Y).range := by
  have e : W.port.ten.cylSb Y (⊤ : Sb (W.F X)) = ⊤ := W.port.ten.cyl_top Y
  rw [← f.push_top, Porthole.cyl, TensorPP.cyl_push, e, Mor.push_top]

end

/-!
## Transporting the bound through active rotations

Change Y first, in fresh space: then the wire exposing U commutes with
the change of Y; thus its whole right whisker is transported.
-/

section
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {S : Store} {W : Stock A S}
variable {X Y X' Y' : A} {s r : ℝ}
variable {K : Sb (W.F (X ⊗ₒ Y))} {L : Sb (W.F (X' ⊗ₒ Y'))}

theorem Spring.turn [W.Sound] (bd : Spring W L s r)
    (can : ∀ t, S.Bank t →
      ∃ (f : Mor (W.F X) (W.F X')) (g : IsoA (W.F Y) (W.F Y')),
        f.Monic ∧ W.stored.Supports t g.hom ∧
        (W.A.wl X g.hom ≫ₐ W.A.wr f Y').push K ≤ L) :
    Spring W K s r := by
  intro U
  obtain ⟨D,⟨e⟩⟩ := W.essSurj U.obj
  let u := e.hom ≫ₐ U.incl
  have us : u.range = U := (e.hom_epic.range_seq _).trans U.range_incl
  obtain ⟨t,tiny,supp⟩ := W.stored.exists_tiny u
  obtain ⟨f,g,hf,hg,le⟩ := can _ (S.bank_top.sdiff tiny)
  have eq : (W.A.wl X g.hom).push (W.port.cyl Y U) = W.port.cyl Y' U := by
    have c := supp.commute hg disjoint_sdiff_self_right
    rw [← us, cylinder_range, ← Mor.range_seq, c.eq, cylinder_range]
    exact (W.A.wlIso D g).hom_epic.range_seq _
  have pushed : (W.A.wl X g.hom ≫ₐ W.A.wr f Y').push (W.port.cyl Y U) =
      W.port.cyl Y' (f.push U) := by
    rw [Mor.seq_push, eq]
    exact (W.port.ten.cyl_push ..).symm
  have rank : rk (f.push U) = rk U := (len W.C).sb_push_monic hf _
  rw [← rank]
  refine (bd _).trans (add_le_add ?_ le_rfl)
  rw [← pushed]
  exact (gap_anti_right le _).trans (Mor.gap_push ..)

/-- Use with `Pair.Swivel.test`. One-sided containment suffices. -/
theorem Spring.swivel [W.Sound] (bd : Spring W L s r)
    (α : IsoA (W.F X) (W.F X')) (β : IsoA (W.F Y) (W.F Y'))
    (test : ∀ m n, Disjoint (S.act m ⊤) (S.act n ⊤) →
      (W.A.map (W.stored.move m α.hom) (W.stored.move n β.hom)).push K ≤ L) :
    Spring W K s r := by
  refine bd.turn ?_
  intro t ht
  obtain ⟨_,_,⟨m,mle⟩,⟨n,nle⟩,_,right,dj⟩ := ht.split
  have d := dj.mono mle nle
  refine ⟨W.stored.move m α.hom, W.stored.moveIso n β,
    (W.stored.moveIso m α).hom_monic, (W.stored.supports_move ..).mono (nle.trans right), ?_⟩
  rw [Stored.moveIso_hom, ← (W.stored.commute_move d _ _).eq]
  exact test _ _ d

end

/-!
## Padding from the active cylinder bound
-/

section
open scoped Ac

variable {A : Ac.{0}} [Tensor A] {S : Store} {W : Stock A S}
variable {X Y X' Y' : A} {s r : ℝ}

lemma lamp_cyl [W.Sound] [QLinear A] (h : W.Prepared)
    (U : Sb (W.F X)) (Y : A) :
    ((W.armor h).lamp ()).wr U Y = W.port.cyl Y U := by
  have b := ((W.armor h).lamp_good ()).bright
  obtain ⟨v,rfl⟩ := b.rich.range U
  erw [b.wr_range, cylinder_range]
  rfl

private lemma linear [Abel A] (h : W.Prepared) : QLinear A where
  isIso_nsmul_aid X n hn := by
    apply h.faithful.of_map_isIso
    have e : W.F.map (n • aid X) = n • W.F.map (aid X) :=
      map_nsmul (W.F.mapHom _ _) _ _
    rw [e, AF.map_aid]
    exact QLinear.isIso_nsmul_aid _ n hn

theorem Spring.gapBound [W.Sound] [Abel A] [Measured A]
    (h : W.Prepared) (sc : W.F.Scales 1)
    {L : Sb (X ⊗ₒ Y)} (g : Spring W (W.F.sub L) s r) :
    GapBound L s r := by
  let : QLinear A := linear h
  have l : loss ((W.armor h).lamp ()) (W.F.sub L) s ≤ r := by
    apply deficit_le
    intro V
    rw [lamp_cyl]
    exact sub_le_iff_le_add'.mpr (g V)
  intro E _ U
  rw [← sc.len_eq, W.len_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right l (W.rank_nonneg _)))
  exact @passive_cost (W.armor h).B _ _ _ ‹Abel A› ‹Measured A› _
    ((W.armor h).lamp_good ()).bright sc L U s

end

/-!
## Upholstering from the small cushion

Melts the annual peak capsule into a cylinder bound
in the active step stock via the expansion functor.
-/

section
open PIT Filter
open scoped Ac Topology

variable {A K : Ac.{0}} [Tensor A] [Tensor K] [QLinear K]
variable {S : Store} {W : Stock A S} {T : TFun K A}
variable [W.Sound]
variable [Abel A] [Measured A] [TensorMeasured A]
variable {I : Type} (U : UFrame I) [Serre.Available.{0}]
variable (h : W.Tight T) (sc : W.F.Scales 1)
variable {x y : I → T.Expansion}
local notation "P" => U.ranked (fun _ => A)
local notation "Q" => U.ranked (fun _ => W.C)
local notation "G" => Stock.Step.functor U (fun _ => W) (fun _ => sc)
local notation "xy " i => W.F (T.contract (x i ⊗ₒ y i))
local notation "small" => h.armor.lamp ()
variable (hx : (U.ranked (fun _ => A)).ok fun i => T.contract (x i))
variable (hy : (U.ranked (fun _ => A)).ok fun i => T.contract (y i))
local notation "X" => ULPlan.obj (U.ranked (fun _ => A)) (fun i => T.contract (x i)) hx
local notation "Y" => ULPlan.obj (U.ranked (fun _ => A)) (fun i => T.contract (y i)) hy

/-- Year latch, from separately wrapped wires onto wrapped tensor. -/
def latch (W : Stock A S) (T : TFun K A) (a b : T.Expansion) :
    IsoA (W.F (T.contract a ⊗ₒ T.contract b)) (W.F (T.contract (a ⊗ₒ b))) :=
  W.F.iso (T.contract.mul a b)

omit [Serre.Available] [Abel A] [Measured A] [TensorMeasured A] in
private lemma through (a b : T.Expansion) (V : Sb (W.F (T.contract a))) :
    (small).wr V b =
      (latch W T a b).hom.push (W.port.cyl (T.contract b) V) := by
  let := T.qLinear_expansion
  let := h.sound_contract
  exact (lamp_cyl h.prepared_contract V b).trans (W.port.pull_cyl T.contract b V)

/-- Fusion onto the joint dish (take q = Pattern.hit). -/
def seam {z : I → W.C} (hz : (Q).ok z) (q : ∀ i, Mor (xy i) (z i)) :
    Mor ((G) (X ⊗ₒ Y)) ((Q).totalObj z) :=
  (Q).map _ _ (fun i => (latch W T (x i) (y i)).hom ≫ₐ q i) ≫ₐ
    ((Q).totalIso z hz).inv

/-- Use with c = Cushion proof, q = Pattern.hit. -/
theorem hem {s r : ℝ}
    (R : Stock.Step U (fun _ => W) (fun _ => sc))
    {z : I → W.C} (hz : (Q).ok z) (q : ∀ i, Mor (xy i) (z i))
    (C : Sb ((Q).totalObj z))
    (c : ∀ V : ∀ i, Sb (W.F (T.contract (x i))),
      s * rk ((Q).totalSub _ V) ≤ gap ((Q).totalSub z
        (fun i => (q i).push ((small).wr (V i) (y i)))) C + r) :
    Spring R.stock ((seam U sc hx hy hz q).pull C) s r := by
  intro V'
  obtain ⟨V,rfl⟩ := (Q).sub_surjective ((G) X) V'
  have rank : rk ((Q).totalSub _ V) = rk ((Q).sub ((G) X) V) := by
    rw [ULPlan.totalSub_eq _ _ ((Q).ok_rep ((G) X))]
    exact (len _).sb_push_monic (IsoA.inv_monic _) _
  change s * rk ((Q).sub ((G) X) V) ≤ gap (R.port.cyl Y ((Q).sub ((G) X) V)) _ + r
  rw [← Mor.gap_gc, R.cyl_sub X Y, seam, Mor.seq_push,
    ← ULPlan.sub_push, ← (Q).totalSub_eq z hz]
  rw [← rank]
  simpa only [through, Mor.seq_push] using! c V

end

/-!
## Step gate user API

1. `hem`: a Cushion price gives a Spring on the ambient active pair of
   step-stock wires at the joint kernel (pulled along the seam). Set q
   equal to Pattern.hit in the small Armor lamp.
2. `Spring.swivel`: optional transmission to new wires through independent
   support rotations.
3. `seat`: resulting rectangular GapBound on passive wires.
-/

section
open Filter
open scoped Ac

variable {A K : Ac.{0}} [Tensor A] [Tensor K]
variable {S : Store} {W : Stock A S} {T : TFun K A}

private lemma prep (h : W.Tight T) : W.Prepared where
  faithful := h.faithful
  handles r t := by
    obtain ⟨_,e,_,k⟩ := h.handles r t
    exact ⟨_,e,_,k⟩
  spread f _ b s := by
    obtain ⟨_,_,w⟩ := h.spread f b s
    exact ⟨_,_,w⟩

variable [W.Sound] [Abel A] [Measured A] [TensorMeasured A]
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable (h : W.Tight T) {sc : W.F.Scales 1}
variable (R : Stock.Step U (fun _ => W) (fun _ => sc))
local notation "P" => U.ranked (fun _ => A)

include h

lemma seat_prepared : R.stock.Prepared := by
  refine prep (R.tight (fun _ => T) (fun _ => h) (TFun.id _) ?_)
  intro Y r eq
  have ok : (P).ok (fun i => T (Y i)) :=
    ⟨r,.of_forall fun i => by rw [← sc.len_eq, W.len_eq, eq]⟩
  exact ⟨(P).obj _ ok,rfl⟩

theorem seat {X Y X' Y' : (P).cat} {s r : ℝ}
    {K : Sb (R.stock.F (X ⊗ₒ Y))} (bd : Spring R.stock K s r)
    {f : Mor X' X} (hf : f.Monic) (g : IsoA Y' Y)
    {L : Sb (X' ⊗ₒ Y')} (le : R.stock.F.sub ((f ⊗ₐ g.hom).push L) ≤ K) :
    GapBound L s r := by
  refine Spring.gapBound (seat_prepared h R) R.scales (bd.turn ?_)
  intro t _
  refine ⟨R.stock.F.map f,R.stock.F.iso g,R.scales.exact.map_monic hf,
    R.stock.stored.supports_passive _ _,?_⟩
  rw [R.scales.exact.sub_push, ← R.stock.A.map_passive, Active.map,
    (Active.Commute.passive_right ..).eq] at le
  exact le

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
