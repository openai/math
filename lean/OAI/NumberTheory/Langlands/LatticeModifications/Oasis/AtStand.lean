module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.DailyLaw

import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.GemPair
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Gemstones
import OAI.NumberTheory.Langlands.LatticeModifications.OasisDawn
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# A UV stand at a running well
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor _root_.Filter _root_.Topology
open ArithmeticShtukas UV

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}

namespace Dial.Open
section
omit [GenericKit] [VelocityKit] [Serre.Available]
variable {p : Nat.Primes} {l : S.Scope p} {g : Dial l a} {t} (h : g.Open D t)

private lemma axis {j} {ax : Face} (c : ax) (slots : ax.slots = {j}) :
    ((j,c.val.2) : Col) = c :=
  Prod.ext (by
    have m : c.val.1 ∈ ax.slots := Finset.mem_image.mpr ⟨_,c.property,rfl⟩
    rw [slots,Finset.mem_singleton] at m
    exact m.symm) rfl

include h
private lemma bayL : (level g).left = g.bayX :=
  congrArg (fun c => (⟨c,g.hi * g.j⟩ : Bay g.pair.fx)) (axis g.left h.twin.left)

private lemma bayR : (level g).right = g.bayY :=
  congrArg (fun c => (⟨c,g.hi * g.j⟩ : Bay g.pair.fy)) (axis g.right h.twin.right)

private lemma high_level (z : Qty) (u : (level g).Wide z) : g.High z := by
  unfold High Above
  rw [← axis g.left h.twin.left,← axis g.right h.twin.right]
  exact u.2
end

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial.high_add {p : Nat.Primes} {l : S.Scope p}
    {g : Dial l a} {v w : Qty} (u : g.bayX.Wide v) (z : g.bayY.Wide w) : g.High (v+w) :=
  ⟨lt_of_lt_of_le u.2 <| Rat.cast_le.mpr <| le_add_of_nonneg_right (z.1.nonneg _),
   lt_of_lt_of_le z.2 <| Rat.cast_le.mpr <| le_add_of_nonneg_left (u.1.nonneg _)⟩

end Dial.Open

variable {ρ : ℝ}

variable [U.CI]

namespace Gem

local notation "oρ" => origin g ρ

namespace Roll

variable {m : Gem R x g W} {Q : StripPair l U (R.fire x g W)}
  (h : Gem.Roll D m ρ Q)
  (era : Empire D R g)
  (lim : Tendsto W U.f atTop)
  (tune : g.Tuned x.t ρ)

include h

private lemma baseAt : Q.BaseAt oρ (level g) x.m m.boilers.recipe := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ l r a b _
  rw [h.licensed.pass.approval.toOpen.bayL] at l
  rw [h.licensed.pass.approval.toOpen.bayR] at r
  exact h.base l r (a.swarm le_rfl) (b.swarm le_rfl)

include era lim tune
variable {fc : Col → S.clock.Color} {z : S.Timbre o.p} {δ : ℝ}
  (colors : ∀ c ∈ g.pair.face, x.t.colors c = fc c) (sync : TagSynch δ (x.t.venue.tag g.pair.x) z)
include colors sync

private lemma deposit
    {u v ε Ω Ξ d} (ok : (circular o D R.ask g ρ fc z).approves u v ε Ω Ξ d)
    (le : d ≤ δ) {k} (ord : x.Orders g k) (eq : k.fare = u+v) :
    (1-ε) * budget (g.price x.t (u+v)) Ω ≤
      rk (Ξ.sup fun i => (x.book o g k).couponW U W (g.spin ρ (venues x.T) i).plaint) := by
  have pay := (era.crown h.licensed ord).redeemed.invests
  rw [eq] at pay
  rcases le_total 0 (g.price x.t (u+v)) with p|p
  · obtain ⟨r,e,equip,sale⟩ :=
      ok.2.2 x h.licensed colors tune (eq ▸ ord.1.white) p k ord eq
    rw [← e] at pay ⊢
    exact sale.sale h.locked ((Dial.syncX h.licensed.pass.approval.toOpen.twin
      h.licensed.pass.approval.climate d).mono fun _ s => s.trans (sync.mono le))
      equip pay W lim
  · -- also robust to the putative negative-price case
    have triviality : budget (g.price x.t (u+v)) Ω = 0 := le_antisymm
      (mul_nonpos_of_nonpos_of_nonneg p MeasureTheory.measureReal_nonneg)
      ((pay.bound Ω).trans' ((Tariff.space_base _).ge.trans (rk_mono bot_le)))
    rw [triviality,mul_zero]
    exact (Tariff.space_base _).ge.trans (rk_mono bot_le)

private lemma quota :
    (circular o D R.ask g ρ fc z).Quota oρ (level g) x.m
      (fun q => budget (g.price x.t q)) Q δ := by
  intro u _ v _ _ _ _ _ _ _ _ _ c l r a b ab ε Ω Ξ d ok le
  rw [h.licensed.pass.approval.toOpen.bayL] at l
  rw [h.licensed.pass.approval.toOpen.bayR] at r
  have fest := (era.gate.opens h.licensed).festival (lim.eventually (eventually_ge_atTop 1))
  obtain ⟨k,eq,focal⟩ := (fest.crew (.inl rfl)).supply ab.white
  have ord : x.Orders g k := ⟨focal, (congrArg g.High eq).mpr (Dial.high_add l r)⟩
  rw [mul_comm (1-ε) c, mul_assoc]
  exact h.numeric l r (a.swarm le_rfl) (b.swarm le_rfl) ord eq ab ok.1
    (h.deposit era lim tune colors sync ok le ord eq)

end Roll

private def papers (m : Gem R x g W) (ρ : ℝ) : StripPair l U (R.fire x g W) :=
  ⟨confetti (origin g ρ) m.left, confetti (origin g ρ) m.right⟩

end Gem

variable [Bear.DailyLaw]

public theorem Empire.stand (era : Empire D R g)
    (lic : x.Licensed D R.ask g) (lim : Tendsto W U.f atTop)
    (pos : 0 < ρ) (tune : g.Tuned x.t ρ) :
    Stand D R.ask g ρ (R.career x g W) (R.movies x g W) x.T x.t := by
  have li := lic.pass.approval
  have op := li.toOpen
  have kl : (origin g ρ).Locked U g.pair.x (venues x.T) :=
    (Dial.syncX op.twin li.climate ρ).mono fun _ s =>
      (s.trans tune).symm
  have kr : (origin g ρ).Locked U g.pair.y (venues x.T) :=
    (kl.and li.sync).mono fun i ⟨s,_,e⟩ => by
      have e : (venues x.T i).tag g.pair.x = (venues x.T i).tag g.pair.y := e
      rw [← e]
      exact s
  have shop := era.workshop lic (lim.eventually (eventually_ge_atTop 1))
  obtain ⟨m,v⟩ := shop.gem
  have h : m.Roll D ρ (m.papers ρ) :=
    ⟨⟨fun _ _ _ => Radian.recipe_univ .., fun _ _ _ => Radian.recipe_univ ..⟩,v,lic,kl,shop⟩
  have byl := shop.bylaw v
  exact ⟨m.papers ρ, m.boilers.recipe, {
    left := by
      rw [op.bayL]
      exact Bear.DailyLaw.daily era.gate lic lim shop.can (.inr (.inl rfl))
        op.lanes.1 pos kl v.left
    right := by
      rw [op.bayR]
      exact Bear.DailyLaw.daily era.gate lic lim shop.can (.inr (.inr rfl))
        op.lanes.2 pos kr v.right
    good := {
      earns := fun u => (byl.earns lim).earns (op.high_level _ u)
      sends := fun u s v => (byl.earns lim).sends (op.high_level _ u) s (op.high_level _ v)
    }
    engages := (byl.engages lim).mono op.high_level
    base := h.baseAt
    quota := fun _ _ _ => h.quota era lim tune
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
