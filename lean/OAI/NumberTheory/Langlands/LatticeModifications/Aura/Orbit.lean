module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Expandable.Ratification
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.FareMono

/-!
# Orbit fusion

Given mixed spend caps and registration over a node range, and a
splitting authority `Bisection`, all spun members generate the gift
of the whole orbit (FG and all growing windows). The rational-fare
part of the growing-window coupons posits the aperture budget; yet
the recession gift, at arbitrary real fares, is identified too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open CategoryTheory.Langlands

open Almanac Anchor Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type} {U : UFrame I}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

open _root_.Topology Oasis
variable [U.CI]

/-- Recession order detection on all growing windows. -/
lemma le_of_reductions {x y : (actualTariff o T s U).Space}
    (le : ∀ W, Tendsto W U.f atTop → reduce W x ≤ reduce W y) : x ≤ y := by
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  let X := (actualTariff o T s U).rep x
  let Y := (actualTariff o T s U).rep y
  let u := (actualTariff o T s U).fee
  have hx : (actualTariff o T s U).Tracks X x := Tariff.tracks_rep ..
  have hy : (actualTariff o T s U).Tracks Y y := Tariff.tracks_rep ..
  apply gap_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (gap_nonneg ..)
  have aux (i : I) :
      ∃ w : ℝ, n i < w ∧ gap (X i) (Y i) / u i ≤
        gap (genRed w (X i)) (genRed w (Y i)) / (u i * max w 0) + ε := by
    have t := (tendsto_gap_genRed (X i) (Y i)).div_const (u i)
    obtain ⟨w,w₁,w₂⟩ := ((eventually_gt_atTop (n i : ℝ)).and
      (t.eventually (le_mem_nhds (sub_lt_self _ hε)))).exists
    refine ⟨w,w₁,?_⟩
    rw [max_eq_left ((Nat.cast_nonneg _).trans w₁.le),mul_comm,← div_div]
    exact sub_le_iff_le_add.mp w₂
  choose W h w using aux
  have t := tendsto_atTop_mono (fun i => (h i).le) (tendsto_natCast_atTop_atTop.comp hn)
  have p := t.eventually (eventually_gt_atTop 0)
  exact le_of_tendsto_of_tendsto' (hx.tendsto_gap hy)
    ((((reduce_tracks p hx).le_iff (reduce_tracks p hy)).mp (le W t)).add_const ε) w

lemma reachesFG {c : Banner l a} {μ} {P : Placard o b T s} {Q : Placard o c T s}
    (p : P.Invests U μ) (q : Q.Invests U μ)
    (wider : ∀ W, Tendsto W U.f atTop → P.giftW U W ≤ Q.giftW U W) :
    P.gift U ≤ Q.gift U := by
  refine fun Ω => p.least fun _ g => le_of_reductions fun W t => ?_
  have e := t.eventually (eventually_gt_atTop 0)
  exact (reduce_tracks e (p.tracks g)).2.ge.trans
    (((p.deploys e).upper g).trans ((wider W t Ω).trans (q.giftW_le e Ω)))

variable [VelocityKit.{0}] [Serre.Available.{0}]

/-- Enough splitting authority for orbit fusion. -/
def Bisection (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {a : S.QuakeShape} {b : Banner l a} {I : Type}
    {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI] {μ},
    Across U (fun V => ∃ r t, P.Registered V r t) → P.Invests U μ →
    ∀ W, Tendsto W U.f atTop → Mask.Split (P.giftW U W) (budget μ)

/-- Growing-window mixed spend pledge. Families suffice at *rational* fares. -/
def Mixed (P : Placard o b T s) (U : UFrame I) (μ : ℝ) (R : Set (l.RootDay a)) : Prop :=
  ∀ W, Tendsto W U.f atTop → ∀ Ω {A : Type} (x : A → l.RootDay a)
    (d : ∀ j, Banner.Plaint {b with root := x j} (venues T)),
    (∀ j, x j ∈ R ∧ (d j).Good U Ω ∧ FareRat (d j).q) →
    (widthTariff o T s U W).Upper (fun j => (view P (x j)).saleW W (d j)) (budget μ Ω)

structure Orbit (P : Placard o b T s) (E : U.Epoch) (r : I → Route I)
    (t : Terrain l (fun _ => a)) (μ : ℝ) (n : Cradle l a) (R : Set (l.RootDay a)) : Prop where
  ordinary : a.Ordinary
  support : n.Supports b
  here : b.root ∈ R
  receipts : ∀ᶠ i in U.f, ∀ x ∈ R, (view P x).Registered (E.inn i) (r i) t
  mixed : Mixed P U μ R
  cred (m : Cradle l a) : m.ref ∈ R → m.nest.Spun → (view P m.ref).Credentials U m μ

namespace Orbit
variable {P : Placard o b T s} {E : U.Epoch} {r : I → Route I}
  {t : Terrain l (fun _ => a)} {μ : ℝ} {n : Cradle l a} {R : Set (l.RootDay a)}
  (h : Orbit P E r t μ n R) {x : l.RootDay a}
include h

omit [U.CI] in
lemma across (hx : x ∈ R) : Across U (fun V => ∃ r t, (view P x).Registered V r t) :=
  .of (averages_epoch E) (h.receipts.mono fun _ p => ⟨_,_,p _ hx⟩)

omit [U.CI] in
lemma expand (hx : x ∈ R) : Expandable U (view P x) := by
  intro Ω d gd
  obtain ⟨_,gt,port,c,le⟩ := gd.round
  obtain ⟨_,_,_,avg,w⟩ := h.across hx
  refine ⟨_,gt,avg.tendsto ?_⟩
  filter_upwards [w,avg.valid gd.toValid,avg.valid gt.toValid] with j hj h₁ h₂
  obtain ⟨_,_,k⟩ := hj
  exact k.sale_mono h₁ h₂ port c le

lemma invests (hx : x ∈ R) : (view P x).Invests U μ :=
  Expandable.invests (h.expand hx) fun W t Ω _ d g => h.mixed W t Ω (fun _ => x) d (fun j => ⟨hx,g j⟩)

/-- In a growing window, all gifts jointly satisfy the budget. -/
lemma covers {W} (w : Tendsto W U.f atTop) (Ω : Plaque S) :
    ∃ z, rk z ≤ budget μ Ω ∧ ∀ x ∈ R, (view P x).giftW U W Ω ≤ z := by
  let A := Σ x : R, {d : Banner.Plaint {b with root := x} (venues T) //
    d.Good U Ω ∧ FareRat d.q}
  have k := (h.mixed W w Ω (fun j : A => j.1) (fun j => j.2)
    (fun j => ⟨j.1.property,j.2.property⟩)).stores
  refine ⟨_,k.bound,?_⟩
  have pos := w.eventually (eventually_gt_atTop 0)
  intro y hy
  have dep := (h.invests hy).deploys pos
  refine dep.least ?_
  intro d g
  obtain ⟨z,zgood,le⟩ := Expandable.quorum (h.expand hy) pos dep g
  exact le.trans (k.upper ⟨⟨y,hy⟩,z.plaint,zgood,z.q,rfl⟩)

variable (master : Master o l) (bis : Bisection o l)
  {m : Cradle l a} (mem : m.ref ∈ R) (spun : m.nest.Spun)
include master mem spun

lemma crowned : (view P m.ref).Crown U m μ :=
  master.crown (h.cred m mem spun) (h.invests mem)

include bis

open scoped RankMetric

lemma absorbsW (hx : x ∈ R) {W} (w : Tendsto W U.f atTop) :
    (view P x).giftW U W ≤ (view P m.ref).giftW U W := by
  choose z cost covers using h.covers w
  have rich := (h.crowned master mem spun).redeemed.long W w
  intro Ω
  refine ge_of_tendsto (rich.converges (fun a => covers a _ mem) cost Ω)
    (.of_forall fun p => ?_)
  rw [← (bis (h.across hx) (h.invests hx) W w).split Ω p]
  exact Finset.sup_mono_fun fun a _ => covers a x hx

lemma absorbs (hx : x ∈ R) :
    (view P x).gift U ≤ (view P m.ref).gift U :=
  reachesFG (h.invests hx) (h.invests mem) (fun _ => h.absorbsW master bis mem spun hx)

omit mem spun
theorem halo : Halo P E r t μ n R := by
  have nh : n.ref ∈ R := h.support.root ▸ h.here
  have c := h.crowned master nh h.support.spun
  have le := fun {x} => h.absorbs master bis nh h.support.spun (x := x)
  have lw := fun {x} => h.absorbsW master bis nh h.support.spun (x := x)
  rw [← h.support.root] at c le lw
  refine ⟨h.ordinary, inferInstance, c, h.support,h.here,h.receipts,
    fun _ => h.invests, fun _ => le, fun _ hx _ => lw hx, ?_, ?_⟩
  · intro m mem sp
    exact ⟨le_antisymm (le mem) (h.absorbs master bis mem sp h.here), h.cred m mem sp⟩
  · intro m mem sp W w
    exact le_antisymm (lw mem w) (h.absorbsW master bis mem sp h.here w)

end Orbit
end OAI.NumberTheory.Langlands.LatticeModifications.Aura
