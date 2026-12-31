module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Mast.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Procurement.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Oyster
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Raising a bond at cofinal appointments

Assumes a loom (authentication horizontally by mirrors and by bonds),
procurement (mirror access and KS bond issuance), and KS squeeze. The reverse (punch → receipts) assumes only
loom. Also given: the feedstock `Spot` for rectangular squeeze.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Atrise
open Pair.Illum ArithmeticShtukas Choreo
open scoped Ac

private theorem strip_exists [Serre.Available.{0}] {I : Type}
    {K : Ac.{0}} [Tensor K] {J : Type} {X : Lot K I} {Y : Lot K J}
    {b : X.U.Branch Y.U} {p : Projector X Y b} (h : p.Plugged) :
    Nonempty p.Band :=
  ⟨⟨_, fun _ h => h, h.whole⟩⟩

section
variable {f : Starlight} {I : Type} {U : UFrame I} {m : f.records I}
  {t : Twin} {p : (f.years I).Buttons} {s : ℕ → ℕ}

theorem pearls_exact (h : Ready U p s t m) {q : PIT.Qty} (w : t.face.White q) :
    ∃ (x : Pearl f U m t.fx) (y : Pearl f U m t.fy), x.fare + y.fare = q := by
  obtain ⟨x, l, _⟩ := oyster h.l (h.good.fx ▸ PIT.Slots.white w {t.x})
  obtain ⟨y, r, _⟩ := oyster h.r (h.good.fy ▸ PIT.Slots.white w {t.y})
  refine ⟨x, y, ?_⟩
  rw [l, r]
  funext c
  simp only [Pi.add_apply, PIT.Qty.onSlots, Finset.mem_singleton]
  split_ifs with x y y
  · exact False.elim (h.good.ne (x.symm.trans y))
  · exact add_zero _
  · exact zero_add _
  rw [add_zero]
  symm
  apply w.supports
  intro hi
  have : c.1 ∈ t.face.slots := Finset.mem_image.mpr ⟨_, hi, rfl⟩
  simp [h.good.slots, x, y] at this

private theorem above (h : Ready U p s t m) {σ : Strait t}
    {q} (w : σ.Wide q) :
    ∃ (x : Pearl f U m t.fx) (y : Pearl f U m t.fy),
      q < x.fare + y.fare ∧ σ.Wide (x.fare + y.fare) := by
  have high := w.add w.1.supports w.1.nonneg
  obtain ⟨x, y, e⟩ := pearls_exact h high.1
  refine ⟨x, y, e.symm ▸ ?_, e.symm ▸ high⟩
  have : t.x ∈ t.face.slots := by simp [h.good.slots]
  obtain ⟨i, p⟩ := w.1.positive _ this
  exact lt_add_of_pos_right _ ⟨w.1.nonneg, fun le => p.not_ge (le _)⟩

variable [Serre.Available.{0}] {Z : Type}

def Spot (r : Recipe U (f.lamp m) Z) (Ω : Z)
    (x : Pearl f U m t.fx) (y : Pearl f U m t.fy) : Prop :=
  ∀ p, (f.see U).sub p = (x.slate.fuse y.slate).pull (r.k (x.fare + y.fare) _ Ω) →
    Pair.stepBank U _ p 0

theorem basin_iff [GeneralizedBooleanAlgebra Z] (h : Ready U p s t m)
    {r : Recipe U (f.lamp m) Z} {wide fee} (good : r.Good (m.station U t.face) wide fee)
    {Ω} {x : Pearl f U m t.fx} {y : Pearl f U m t.fy}
    {w : Interlaced t.face x y} (high : wide (x.fare + y.fare)) :
    Basin h x y w (r.k (x.fare + y.fare) _ Ω) ↔ Spot r Ω x y := by
  simp only [Basin, bundle_buy x y (knotGraft h.good) w h.xy good high Ω]
  rfl

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (P.seat.script.theme I).Records}

variable (P t θ j U d m)

/-- Authenticity through mirrors and through bonds. Only needed on unit stickers. -/
structure Loom : Prop where
  paint {y s} (h : P.Curtain t θ j U d m y s)
      (z : Pearl P.playing U m θ.pair.face) (hi : (θ.high j).Wide z.fare)
      {Ω k} (u) :
    P.Accrues t θ j U m z.toBuoy Ω k →
      let Y := ((P.shadow t y).seat.years I).harbor U θ.pair.face ((P.pulp t).project m)
      Paints h.plug.flash.left (Flash.right (.id U) Y.H)
        (((z.strip u).place h.plug).total z.valid.holds) k (s.k z.fare (z.batch Y) Ω)
  earns {C r} (b : P.Bond t θ j U d m r C)
      (z : Pearl P.playing U m θ.pair.face) (hi : (θ.high j).Wide z.fare)
      {Ω} (a : C.Allows Ω) :
    P.Accrues t θ j U m z.toBuoy Ω (r.k z.fare z.slate.box Ω)

def Vouches (r : (P.role d m).sheets) (C : Worth.Patch S) : Prop :=
  ∀ (z : Pearl P.playing U m θ.pair.face), (θ.high j).Wide z.fare →
  ∀ Ω k, P.Accrues t θ j U m z.toBuoy (C.crop Ω) k ↔
    k = r.k z.fare z.slate.box Ω

variable {P t θ j U d m}
  {C : Worth.Patch S}
  {y : P.Suit}
  {s : ((P.shadow t y).role d ((P.pulp t).project m)).sheets}
  {r : (P.role d m).sheets}

theorem Loom.vouches {D} (l : P.Loom t θ j U d m)
    (p : Procurement W D) (v : P.Scene t θ j D)
    (b : P.Bond t θ j U d m r C) :
    P.Vouches t θ j U d m r C := by
  have unique : ∀ (z : Pearl P.playing U m θ.pair.face), (θ.high j).Wide z.fare →
      ∀ Ω k, P.Accrues t θ j U m z.toBuoy (C.crop Ω) k → k = r.k z.fare z.slate.box Ω := by
    intro z hi Ω k earn
    rcases b.back with ⟨rfl, _⟩ | ⟨y, s, h, c⟩
    · let := b.ci
      obtain ⟨y, s, h⟩ := p.mirror v b.rank
      obtain ⟨u⟩ := strip_exists h.plug
      exact (l.paint h z hi u earn).eq_of_eq h.plug.flash.left_scales.faithful_one
        (l.paint h z hi u (l.earns b z hi rfl)) rfl
    · obtain ⟨u⟩ := strip_exists h.plug
      exact (l.paint h z hi u earn).eq_of_eq h.plug.flash.left_scales.faithful_one
        (c (z.strip u) hi z.wave z.valid.holds Ω) rfl
  intro z hi Ω k
  refine ⟨unique z hi Ω k, fun e => ?_⟩
  have a := l.earns b z hi (C.allows Ω)
  exact ((unique z hi Ω _ a).trans e.symm) ▸ a

private theorem buys [SqueezeKS] (l : P.Loom t θ j U d m)
    (h : P.Curtain t θ j U d m y s)
    (z : Pearl P.playing U m θ.pair.face)
    {q} (low : (θ.high j).Wide q) (lt : q < z.fare)
    {Ω k} (earn : P.Accrues t θ j U m z.toBuoy Ω k) :
    KSAll h.plug s Ω q := by
  have hi := low.mono lt.le z.wave.white.supports
  obtain ⟨u⟩ := strip_exists h.plug
  have point : KSPoint h.plug s Ω z.fare :=
    ⟨_, _, _, _, zero_lt_one, z.wave, _, u, z.strip u, z.valid.holds, k, l.paint h z hi u earn⟩
  have ray : θ.pair.face.Sunray (z.fare - q) := by
    refine ⟨fun i ni => ?_, sub_nonneg.mpr lt.le, (sub_pos.mpr lt).ne'⟩
    change z.fare i - q i = 0
    rw [low.1.supports i ni, hi.1.supports i ni, sub_self]
  have a := h.booked.claim
  intro a' w d' c sw
  refine SqueezeKS.test (h := h.plug) (z := Ω) h.ready a.ready h.hit h.air.ignited.replicate
    a.hi ⟨a.active.live, a.active.kept⟩ a.high low ray ?_ ?_ sw
  · rwa [add_sub_cancel]
  · rwa [add_sub_cancel]

theorem Cofi.raises [SqueezeKS] {D} [U.CI] (e : P.Cofi t θ j U m C)
    (v : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
    (l : P.Loom t θ j U d m) (p : Procurement W D) :
    ∃ r, P.Bond t θ j U d m r C ∧ P.Vouches t θ j U d m r C := by
  obtain ⟨y, s, h⟩ := p.mirror v rank
  obtain ⟨r, b, -⟩ := p.issue (C := C) h fun Ω a q lo => by
    obtain ⟨x, y, ⟨w, _, _, earn⟩, lt⟩ := e h.ready Ω a q lo
    exact buys l h (jewel h.ready x y w) lo lt earn
  exact ⟨r, b, l.vouches p v b⟩

variable {x : Pearl P.playing U m θ.pair.fx} {y' : Pearl P.playing U m θ.pair.fy}

theorem Loom.receipt (l : P.Loom t θ j U d m)
    (b : P.Bond t θ j U d m r C)
    (high : (θ.high j).Wide (x.fare + y'.fare))
    {Ω} (a : C.Allows Ω) (g : Spot r Ω x y') :
    P.Receipt t θ j U m b.ready Ω x y' := by
  let z := jewel b.ready x y' (Pearl.joint b.ready x y')
  exact ⟨_, _, (basin_iff b.ready b.good high).mpr g, l.earns b z high a⟩

theorem Loom.cofi (l : P.Loom t θ j U d m)
    (b : P.Bond t θ j U d m r C)
    (p : Punch (f := P.playing) θ.pair U m r (θ.high j).Wide) : P.Cofi t θ j U m C := by
  intro h Ω a _ low
  obtain ⟨x, y, lt, hi⟩ := above (f := P.playing) h low
  exact ⟨x, y, l.receipt b hi a (p x y hi (Pearl.joint h x y) Ω), lt⟩

theorem Vouches.above (g : P.Vouches t θ j U d m r C) (b : P.Bond t θ j U d m r C)
    (e : P.Cofi t θ j U m C)
    {q} (low : (θ.high j).Wide q) (Ω) :
    ∃ (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy),
      q < x.fare + y.fare ∧ Spot r Ω x y := by
  obtain ⟨x, y, ⟨w, k, tank, earn⟩, lt⟩ := e b.ready _ (C.allows Ω) _ low
  have hi := low.mono lt.le w.white.supports
  have f := (g (jewel b.ready x y w) hi Ω k).mp earn
  subst k
  exact ⟨x, y, lt, (basin_iff b.ready b.good hi).mp tank⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
