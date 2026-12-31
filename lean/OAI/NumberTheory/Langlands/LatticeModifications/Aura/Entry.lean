module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
import OAI.NumberTheory.Langlands.LatticeModifications.PointFull
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.FareMono
import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint

/-!
# Individual jet descent

A criterion ensuring both inputs of a placard sale are drawn from
the respective ordinary sections, by testing at months.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura
open Anchor Almanac Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type} {U : UFrame I}
  {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

abbrev Selections (S : FieldSetup F) (o : Outpost B) (I : Type) :=
  I → ∀ w, o.Cuts S w

structure Enters (T : I → Terrain l (fun _ => a)) (U : UFrame I)
    (p : Selections S o I) (w : I → Sigils) (J : ∀ i, o.Cuts S (w i)) (r : ℝ) : Prop where
  rank : Tendsto (fun i => rk (J i) / (T i).unit B.gears (w i)) U.f (𝓝 r)
  under : Tendsto (fun i => gap (J i) (p i _) / (T i).unit B.gears (w i)) U.f (𝓝 0)

omit [VelocityKit] [Serre.Available] in
lemma enters_back {p : Selections S o I} {w w' : I → Sigils} {J r}
    (e : w' =ᶠ[U.f] w)
    (h : Enters T U p w' (fun i => redirect o S (w' i) (J i)) r) :
    Enters T U p w J r := by
  constructor
  · exact h.rank.congr' (e.mono fun i hi => by dsimp only; rw [hi, redirect, changeWord_self])
  · exact h.under.congr' (e.mono fun i hi => by dsimp only; rw [hi, redirect, changeWord_self])

section
variable {r : Route I} {t : Terrain l (fun _ => a)} {A : Badges} {j : ℕ}
  {f : Fleck (venues T) j} {x : l.RootDay a}
  {h u : ℝ} {paper : ℝ → ∀ i, o.Cuts S (A.withZoom (r.zoom i))}
  (g : Offer U r t A f x h u paper)

include g

/-- Strong because the spot tests eventually all lie in one tier of ordinary coverage. -/
lemma Offer.strong {y} (p : Terrain.Prize o T t U r.zoom A y) :
    (r.lease o T t A f).job.Strong U u y := by
  obtain ⟨n,e⟩ := g.allows
  intro ε hε
  filter_upwards [e,p.hits n (ε/u) (div_pos hε g.height.1)] with i hi hp
  filter_upwards [eventually_gt_atTop 0] with D hD
  rintro s ⟨P,hP,rfl⟩
  have pos := (mul_pos g.height.1 hD).le
  refine (PointJob.scaledGap _ _ pos).trans ((mul_le_mul_of_nonneg_left
    (hp _ ⟨P,hi D hD P hP,rfl⟩) pos).trans_eq ?_)
  have hn := g.height.1.ne'
  field_simp
  rfl

variable {p : Selections S o I}

lemma Offer.enters [U.CI]
    (tests : Agenda.Pass (Tender.agendas (Tender.actual o T)) U (Tender.lot A r.zoom)
      (fun i => p i _)) :
    Enters T U p (Tender.lot A r.zoom) (paper u) (f.blot.rent u) := by
  have slots : A.slots.card = 1 := by rw [g.slots,Finset.card_singleton]
  have strong := g.strong ((Terrain.pass_iff o g.valid _).mp (Tender.pass_iff.mp tests slots))
  have full := g.issues.settled.full g.height
  have pos := (r.lease o T t A f).positive U
  have near := g.jet.deep.near strong.deep full (g.jet.small pos)
  constructor
  · have e : (r.lease o T t A f).job.r u = f.blot.rent u :=
      (congrArg (· * _) (t.sigma A)).trans (one_mul _)
    rw [← e]
    exact g.jet.rank.congr fun i => congrArg (_ / ·) (r.cap_unit o T t A i)
  · refine tendsto_order.mpr ⟨fun ε neg => .of_forall fun i =>
      neg.trans_le (div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le),?_⟩
    intro ε pos
    filter_upwards [near _ (half_pos pos)] with i hi
    apply lt_of_le_of_lt _ (half_lt_self pos)
    rw [div_le_iff₀ (Terrain.unit_pos ..)]
    rw [zero_add] at hi
    exact hi.trans_eq (congrArg (_ * ·) (r.cap_unit o T t A i))

end

abbrev jx (P : Placard o b T s) (d : b.Plaint (venues T)) (i : I) : o.Cuts S (s i).x :=
  let f := b.left d.port d.c
  P.x i (f.center i) f.blot d.q.1

abbrev jy (P : Placard o b T s) (d : b.Plaint (venues T)) (i : I) : o.Cuts S (s i).y :=
  let f := b.right d.port d.c
  P.z i (f.center i) f.blot d.q.2

omit [VelocityKit] [Serre.Available] in
lemma coupon_sale (P : Placard o b T s) (d : b.Plaint (venues T)) (i : I) :
    P.sale d i = (s i).actual S o (jx P d i) (jy P d i) := rfl

abbrev Proportionate (T : I → Terrain l (fun _ => a)) (s : I → Shipment)
    (gears : Gears) (i : I) :=
  (s i).Sound ∧
  (T i).unit gears (s i).w = (T i).unit gears (s i).x * (T i).unit gears (s i).y

/-- Descent of each input to a placard sale. -/
structure Bilateral (P : Placard o b T s) (U : UFrame I) (p : Selections S o I)
    (d : b.Plaint (venues T)) : Prop where
  left : Enters T U p (fun i => (s i).x) (jx P d) ((b.left d.port d.c).blot.rent d.q.1)
  right : Enters T U p (fun i => (s i).y) (jy P d) ((b.right d.port d.c).blot.rent d.q.2)

abbrev Tests (T : I → Terrain l (fun _ => a)) (s : I → Shipment) (U : UFrame I)
    (p : Selections S o I) :=
  Agenda.Checks (Tender.agendas (Tender.actual o T)) U (fun i => (s i).w) p

variable {P : Placard o b T s} {d : b.Plaint (venues T)}
  {t : Terrain l (fun _ => a)} {p : Selections S o I}

lemma proportionate {r} (reg : P.Registered U r t) :
    ∀ᶠ i in U.f, Proportionate T s B.gears i := by
  filter_upwards [reg.sound,reg.route] with i hi e
  have eq := reg.fees e
  rw [Route.cap_unit,Route.cap_unit] at eq
  refine ⟨hi,eq.trans ?_⟩
  rw [← e]

lemma Matched.bilateral [U.CI] {r} (h : Matched P U r t d) (ok : Tests T s U p) :
    Bilateral P U p d := by
  have ex : Tender.lot r.X r.zoom =ᶠ[U.f] fun i => (s i).x :=
    h.rectangle.mono fun _ hi => congrArg Shipment.x hi.1
  have ey : Tender.lot r.Y r.zoom =ᶠ[U.f] fun i => (s i).y :=
    h.rectangle.mono fun _ hi => congrArg Shipment.y hi.1
  refine ⟨enters_back ex (h.left.enters ?_),enters_back ey (h.right.enters ?_)⟩
  · intro n
    filter_upwards [ok n,h.rectangle] with i oi hi
    refine oi _ ?_
    rw [← hi.1]; exact Badges.withZoom_mono h.part.cat.left
  · intro n
    filter_upwards [ok n,h.rectangle] with i oi hi
    refine oi _ ?_
    rw [← hi.1]; exact Badges.withZoom_mono h.part.cat.right

variable {E : U.Epoch} {r : I → Route I} {μ n R}

lemma Halo.fees (h : Halo P E r t μ n R) :
    ∀ᶠ i in U.f, Proportionate T s B.gears i :=
  E.eventually_iff.mpr (h.receipts.mono fun _ hi => proportionate (hi _ h.here))

omit [VelocityKit] [Serre.Available] in
lemma enters_months {w J x}
    (h : ∀ᶠ i in U.f, Enters T (E.inn i) p w J x) :
    Enters T U p w J x :=
  ⟨fun _ k => E.eventually_iff.mpr (h.mono fun _ hi => hi.rank k),
   fun _ k => E.eventually_iff.mpr (h.mono fun _ hi => hi.under k)⟩

lemma Halo.bilateral (h : Halo P E r t μ n R)
    (ok : ∀ᶠ i in U.f, Tests T s (E.inn i) p)
    {x} (hx : x ∈ R) {c : Banner.Plaint {b with root := x} (venues T)} (v : c.Valid U) :
    Bilateral (view P x) U p c := by
  have months : ∀ᶠ i in U.f, Bilateral (view P x) (E.inn i) p c := by
    filter_upwards [h.receipts,h.offers hx v,ok] with i reg offer tests
    let := (reg x hx).ci
    exact offer.bilateral tests
  exact ⟨enters_months (months.mono fun _ hi => hi.left),
    enters_months (months.mono fun _ hi => hi.right)⟩

omit [VelocityKit] [Serre.Available]

lemma Enters.rank_inf {w J x}
    (h : Enters T U p w J x) :
    Tendsto (fun i => rk (J i ⊓ p i _) / (T i).unit B.gears (w i)) U.f (𝓝 x) := by
  simpa only [gap,sub_div,Pi.sub_apply,sub_sub_cancel,sub_zero] using h.rank.sub h.under

theorem Bilateral.clip (h : Bilateral P U p d)
    (fees : ∀ᶠ i in U.f, Proportionate T s B.gears i) :
    Tendsto (fun i =>
      rdist ((s i).actual S o (jx P d i ⊓ p i _) (jy P d i ⊓ p i _)) (P.sale d i) /
        (T i).unit B.gears (s i).w) U.f (𝓝 0) := by
  have k := (h.left.rank.mul h.right.rank).sub (h.left.rank_inf.mul h.right.rank_inf)
  rw [sub_self] at k
  refine k.congr' (fees.mono fun i hi => ?_)
  dsimp only
  rw [div_mul_div_comm,div_mul_div_comm,← hi.2,← sub_div]
  rw [coupon_sale, rdist_of_le _, Shipment.rk_actual S o hi.1, Shipment.rk_actual S o hi.1]
  exact (s i).freight_mono S o.sys inf_le_left inf_le_left

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
