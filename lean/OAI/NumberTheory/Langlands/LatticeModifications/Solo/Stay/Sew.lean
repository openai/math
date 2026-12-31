module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitchback
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Procurement.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Sewing

Dovetail accrual tests through two mirrors, using only
one-point kernel squeeze at a cofinal set of apertures.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission ArithmeticShtukas Gig Choreo Cuisine Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {D : Daylight S}

variable {d d' : Deck U} {m n : (P.seat.script.theme I).Records}
  {C : Worth.Patch S}
  {y y' : P.Suit} {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}
  {s' : ((P.shadow t y').role d' ((P.pulp t).project n)).sheets}

local notation "Y" => Years.harbor (P.seat.years I) U θ.pair.face n
local notation "X" => Years.harbor (P.seat.years I) U θ.pair.face m

abbrev Curtain.band (h : P.Curtain t θ j U d m y s) :
    (((P.pulp t).jump y U).calendar.harbor θ.pair.face m ((P.pulp t).project m)).Band :=
  ⟨_, fun _ => id, h.plug.whole⟩

/-- Passes mirror test for this mask. -/
def Curtain.Thread (h : P.Curtain t θ j U d m y s)
    {z : Buoy I W.bg.N.op} (a : z.Valid X) (Ω) (k) :=
  let Y' := ((P.shadow t y).seat.years I).harbor U θ.pair.face ((P.pulp t).project m)
  Paints h.plug.flash.left (Flash.right (.id U) Y'.H)
    (((z.strip h.band).place h.plug).total a.holds)
    k (s.k z.fare (z.batch Y') Ω)

/-- All bonds supply threads at the crops of masks. -/
def Curtain.Stocks (h : P.Curtain t θ j U d m y s) :=
  ∀ {C r}, P.Bond t θ j U d m r C →
    ∀ {z : Buoy I W.bg.N.op} (a : z.Valid X), (θ.high j).Wide z.fare →
      ∀ Ω, h.Thread a (C.crop Ω) (r.k z.fare (z.batch X) Ω)

/-- Mirrors that witness stock on both sides with the thread tests agreeing
on all common buoys. -/
structure Needles (h : P.Curtain t θ j U d m y s)
    (g : P.Curtain t θ j U d' n y' s') : Prop where
  left : h.Stocks
  right : g.Stocks
  twist {z : Buoy I W.bg.N.op} (a : z.Valid X) (b : z.Valid Y)
      (e : climbs (P.seat.years I) m n U (z.batch X)) :
    (θ.high j).Wide z.fare →
    ∀ Ω k, h.Thread a Ω k ↔ g.Thread b Ω ((climb e).sub k)

namespace Curtain

private lemma uniq {h : P.Curtain t θ j U d m y s}
    {z : Buoy I W.bg.N.op} {a : z.Valid X} {Ω k₁ k₂}
    (p : h.Thread a Ω k₁) (q : h.Thread a Ω k₂) : k₁ = k₂ := by
  apply h.plug.flash.left_scales.faithful_one.sub_injective
  exact (IsoA.sub _).injective (Eq.trans p (Eq.symm q))

private lemma by_points [SqueezeKS] (h : P.Curtain t θ j U d m y s)
    (w : Procurement W D)
    (p : ∀ Ω, ∀ q, (θ.high j).Wide q → KSPoint h.plug s (C.crop Ω) q) :
    ∃ r, P.Bond t θ j U d m r C := by
  suffices ∀ Ω, C.Allows Ω → ∀ q, (θ.high j).Wide q → KSAll h.plug s Ω q by
    obtain ⟨r,c,-⟩ := w.issue h this
    exact ⟨r,c⟩
  intro Ω allow q b
  have k := h.booked.claim
  have u := b.1
  have ray : θ.pair.face.Sunray q :=
    ⟨u.supports,u.nonneg, by
      rintro rfl
      simpa using k.lo.nonneg.trans_lt b.2.1⟩
  have g := b.add u.supports u.nonneg
  apply SqueezeKS.test h.ready k.ready h.hit h.air.ignited.replicate
    k.lo ⟨k.active.live,k.active.kept⟩ k.high b ray g
  exact show KSPoint _ _ _ _ from
    (show C.crop Ω = Ω from allow) ▸ p Ω _ g

private lemma point {h : P.Curtain t θ j U d m y s}
    {z : Buoy I W.bg.N.op} {a : z.Valid X} {Ω k}
    (swell : ∃ c, 0 < c ∧ Afloat X z c)
    (p : h.Thread a Ω k) :
    KSPoint h.plug s Ω z.fare := by
  obtain ⟨_,pos,w⟩ := swell
  exact ⟨_,_,_,_,pos,w,_,_,z.strip h.band,a.holds,_,p⟩

end Curtain

-- Find a buoy billed at both stations, carrying positive charge in both.
omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [VelocityKit] [Reamp] in
private theorem common_buoy {K : Ac.{0}} [Tensor K] {S : Theme I} {x : Years K S}
    {m n : S.Records} {p : x.Buttons} {s : ℕ → ℕ} {F : Face}
    (m₀ : Primed U p s F m) (n₀ : Primed U p s F n)
    (r : Rise U F m F n) {q} (w : F.White q) :
    let A := x.harbor U F m
    let B := x.harbor U F n
    ∃ z : Buoy I K, z.fare = q ∧ z.Valid A ∧ z.Valid B ∧
      climbs x m n U (z.batch A) ∧
      (∃ c, 0 < c ∧ Afloat A z c) ∧
      (∃ c, 0 < c ∧ Afloat B z c) := by
  intro A B
  obtain ⟨_,g⟩ := m₀.geo.stores
  obtain ⟨z,rfl,-,a,wa⟩ := g q w _ zero_lt_one
  have e := (r.collars m₀ n₀).climbs (homes_swell wa)
  have b : z.Valid B :=
    ⟨(r.follow n₀).focal rfl a.focal, ULPlan.ranked_ok_congr e a.holds⟩
  obtain ⟨c,wb⟩ := n₀.geo.float b
  refine ⟨_,rfl,a,b,e,⟨_,zero_lt_one,wa⟩,_,?_,wb⟩
  let jump := climb e
  have u := (len _).iso jump
  have v := (m₀.geo.worth.price wa).symm.trans u
  have y := n₀.geo.worth.price wb
  have k := v.trans y
  exact pos_of_mul_pos_left
    ((mul_pos zero_lt_one (m₀.geo.pos w)).trans_eq k)
    (n₀.geo.pos w).le

variable [Solver] [SqueezeKS]

private theorem Needles.hem {h : P.Curtain t θ j U d m y s}
    {g : P.Curtain t θ j U d' n y' s'} (w : Needles h g)
    (mask : Procurement W D) (rise : Rise U θ.pair.face m θ.pair.face n) :
    P.Hem t θ j U d m d' n := by
  constructor
  · intro C
    constructor
    · rintro ⟨_,c⟩
      refine g.by_points mask ?_
      intro Ω q hi
      obtain ⟨z,rfl,a,b,e,-,sw⟩ := common_buoy h.ready.xy g.ready.xy rise hi.1
      exact Curtain.point sw ((w.twist a b e hi _ _).mp (w.left c a hi Ω))
    · rintro ⟨r,c⟩
      refine h.by_points mask ?_
      intro Ω q hi
      obtain ⟨z,rfl,a,b,e,sw,-⟩ := common_buoy h.ready.xy g.ready.xy rise hi.1
      have l := w.right c b hi Ω
      let i := climb e
      obtain ⟨k, h⟩ := i.sub.surjective (r.k z.fare (z.batch Y) Ω)
      rw [← h] at l
      exact Curtain.point sw ((w.twist a b e hi _ k).mpr l)
  · intro C r s c d
    refine (Solver.rise c.ready d.ready rise _).high c.active.live d.active.live
      (etch_backs _ _ _) (etch_backs _ _ _) ?_
    intro z a hi b e Ω
    have k := Curtain.uniq ((w.twist a b e hi _ _).mp (w.left c a hi Ω)) (w.right d b hi Ω)
    exact k

theorem hem_of_needles (mask : Procurement W D)
    (scene : P.Scene t θ j D) (h : (P.pulp t).RankDeck θ.pair.face d m)
    (g : (P.pulp t).RankDeck θ.pair.face d' n)
    (rise : Rise U θ.pair.face m θ.pair.face n)
    (w : ∀ {y s y' s'} (h : P.Curtain t θ j U d m y s) (g : P.Curtain t θ j U d' n y' s'),
      Needles h g) :
    P.Hem t θ j U d m d' n := by
  by_cases ci : U.CI
  · obtain ⟨_,_,a⟩ := mask.mirror scene h
    obtain ⟨_,_,b⟩ := mask.mirror scene g
    exact (w a b).hem mask rise
  · exact ⟨⟨fun p => (ci p.choose_spec.ci).elim, fun p => (ci p.choose_spec.ci).elim⟩,
      fun c => (ci c.ci).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
