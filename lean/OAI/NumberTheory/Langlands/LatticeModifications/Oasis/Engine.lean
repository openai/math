module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Boiler
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Projection
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Hauling boiler invoices

If we can haul steam between loads of the same quantity and positive
mass, the price of any finite book of invoices (based on the kernels)
is the same on such loads. It issues two certificates:

* stability (`Stairs`) of spend, the missing input to annual deployment;
* after deployment, a `Counter` on **any** Swell (not just a sticker),
  with the coupon sales of **any** sticker at the same quantity.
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

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma iso_fee {C : Ac} [Abel C] [Measured C] {X Y : C} (i : IsoA X Y)
    {A : Type} {u : A → Sb X} {v : A → Sb Y} (n : Finset A)
    (carry : ∀ j ∈ n, i.hom.push (u j) = v j) :
    len C (n.inf u).quot = len C (n.inf v).quot := by
  have e : i.hom.push (n.inf u) = n.inf v := by
    rw [i.push_eq_pull]
    refine eq_of_forall_le_iff fun z => ?_
    rw [← Mor.push_le_iff, Finset.le_inf_iff, Finset.le_inf_iff]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [← carry j hj, Mor.push_le_iff, i.push_eq_pull]
  rw [← e]
  refine add_left_cancel (a := (len C).sb (i.hom.push (n.inf u))) ?_
  rw [Length.sb_add_quot, Length.sb_push_monic _ i.hom_monic, Length.sb_add_quot]
  exact (len C).iso i

local notation "K" => R.career x g W
local notation "M" => R.auto x g W
local notation "p" => R.fire x g W
local notation "tkt" => g.b.Invoice (venues x.T)


private lemma boost (hw : Hardware D R) (fest : Festival R x g W)
    {k : Sticker I} (ord : x.Orders g k) {c : ℝ} (nn : 0 ≤ c) :
    ∃ X, Buoy.Valid (K).lot ⟨k,X⟩ ∧ Billable K ⟨k,X⟩ c ∧
      Swell M (K).st k.fare (Buoy.batch ⟨k,X⟩ (K).lot) (fun i => (k.bag i).width) k.mark c := by
  let X := fun i => G.aux (c / (K).st.unit k.mark i)
  have bill : Billable K ⟨k,X⟩ c := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(fest.crew (.inl rfl)).runs.pos k ord.1] with i pos
    exact ((congrArg (· * _) (hw.ready.on.aux (div_nonneg nn pos.1.le))).trans
      (div_mul_cancel₀ _ pos.1.ne')).symm
  have vb := buoy_valid fest.ready.xy ord.1 (hw.price.mp bill)
  exact ⟨_,vb.1,bill,vb.2⟩

omit [VelocityKit] in
private lemma noload (fest : Festival R x g W)
    {q b y m} (ha : Swell M (K).st q b y m 0) (v : Sb (meal U p b)) :
    len _ v.quot = 0 := by
  obtain ⟨_,cal,_⟩ := fest.ready.xy.calories
  have e := cal.worthy.price ha
  refine le_antisymm ?_ ((len _).nonneg _)
  have e0 : len _ (meal U p b) = 0 := e.trans (zero_mul _)
  rw [← (len _).sb_add_quot v] at e0
  exact (le_add_of_nonneg_left ((len _).nonneg _)).trans_eq e0

namespace Boilers.Steam

section
variable {w : Boilers R x g W} {ok : g.b.Invoice (venues x.T) → Prop} (hot : w.Steam ok)
  (hw : Hardware D R) (fest : Festival R x g W)
  (haul : Hauls (R.career x g W).st (R.fire x g W) g.pair)
  {k : Sticker I} (ord : x.Orders g k)
include hot hw fest haul ord

/-- Stability certificate at any sticker, on any Swell of positive mass
at its quantity. No investment assumption. -/
theorem spend {b y m c} (ha : Swell M (K).st k.fare b y m c) (pos : 0 < c)
    {A : Type} (d : A → tkt) (n : Finset A)
    (valid : ∀ j ∈ n, ok (d j)) :
    Tendsto (Crest.spend U (x.book o g k) W (fun j => (d j).plaint) n) U.f
      (𝓝 (len _ (n.inf (fun j => w.wrap.k k.fare b (d j))).quot / c)) := by
  obtain ⟨X,v,bill,hb⟩ := boost hw fest ord pos.le
  obtain ⟨i,path⟩ := haul ha hb pos
  have carry := hot.dispatch ord.2 ha hb path
  let t : Buoy I B.N.op := ⟨k,X⟩
  erw [iso_fee i (u := fun j => w.wrap.k k.fare b (d j))
      (v := fun j => w.wrap.k t.fare (t.batch (K).lot) (d j)) n
      (fun j hj => carry _ (valid j hj)), ← Radar.gap_len]
  have rd := hot.radar (t := t) ord.2 v bill
  refine (rd.sale pos d n valid).congr fun j => ?_
  rw [Finset.sup_apply]
  rfl

theorem equal_spend {k'} (ord' : x.Orders g k') (e : k.fare = k'.fare)
    {A : Type} (d : A → g.b.Plaint (venues x.T)) (n : Finset A)
    (valid : ∀ j (t : tkt), d j = t.plaint → ok t)
    (rat : ∀ j, FareRat (d j).q) :
    Tendsto (fun i => Crest.spend U (x.book o g k) W d n i -
      Crest.spend U (x.book o g k') W d n i) U.f (𝓝 0) := by
  obtain ⟨_,_,_,ha⟩ := boost hw fest ord zero_le_one
  have rt (j : A) : ∃ t : tkt, d j = t.plaint := by
    obtain ⟨q,r⟩ := rat j
    refine ⟨⟨(d j).port,q,(d j).c⟩,?_⟩
    unfold Banner.Invoice.plaint
    dsimp
    rw [← r]
  choose t eq using rt
  obtain rfl : d = fun j => (t j).plaint := funext eq
  have z := hot.spend hw fest haul ord ha zero_lt_one t n fun j _ => valid j _ rfl
  rw [e] at ha z
  have h := z.sub (hot.spend hw fest haul ord' ha zero_lt_one t n fun j _ => valid j _ rfl)
  rwa [sub_self] at h

end
variable {w : Boilers R x g W} (hot : w.Steam (fun d => d.Valid U))
  (hw : Hardware D R) (fest : Festival R x g W)
  (haul : Hauls (R.career x g W).st (R.fire x g W) g.pair)
  {k : Sticker I} (ord : x.Orders g k)
include hot hw fest haul ord

theorem level {k'} (ord' : x.Orders g k') (e : k.fare = k'.fare) :
    Crest.Level FareRat U (x.book o g k) (x.book o g k') W := by
  intro Ω A d good n
  refine hot.equal_spend hw fest haul ord ord' e d n ?_ fun j => (good j).2
  exact fun j t et => show t.plaint.Valid U from et ▸ (good j).1.toValid

/-- Floor certificate at any sticker after deployment. -/
theorem counter {μ} (dep : (x.book o g k).Deploys U μ W)
    {b y m c} (ha : Swell M (K).st k.fare b y m c) :
    Counter U (x.book o g k) W c (w.wrap.k k.fare b) := by
  have nn : 0 ≤ c := by
    obtain ⟨_,cal,_⟩ := fest.ready.xy.calories
    exact nonneg_of_mul_nonneg_left ((cal.worthy.price ha).le.trans' ((len _).nonneg _)) (cal.pos ha.white)
  refine ⟨nn, ?_⟩
  intro Ω n good
  rcases nn.eq_or_lt with rfl | pos
  · rw [zero_mul]
    exact noload fest ha _
  have z := hot.spend hw fest haul ord ha pos id n fun j hj => (good j hj).toValid
  rw [mul_comm]
  refine (div_eq_iff pos.ne').mp (tendsto_nhds_unique z ?_)
  have joins := Tariff.Tracks.finset_sup
    («p» := fun d : tkt => (x.book o g k).saleW W d.plaint)
    (q := fun d => (x.book o g k).couponW U W d.plaint)
    (s := n)
    (fun d hd => dep.tracks (good d hd))
  exact joins.tendsto_rk

end Boilers.Steam

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
