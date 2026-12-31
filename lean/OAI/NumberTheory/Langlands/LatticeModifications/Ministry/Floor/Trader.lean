module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Bearer
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Depot

/-!
# Agents

Unary labor available for movement at the pricing station.

An agent is either a coupon bearer, or a member of a *crew*, a family
of moves licensed also in other depots (for matching fees), closed
under raising the pay. The second clause allows receiving composite
workers (not necessarily coupons) from a synchronized unary policy,
without referring to that policy's detailed construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open Pillar (Button Annual)
namespace Floor
variable (Q : Floor r h e) (d : Bool) {Y : I → Tokens}

/-- License is available also in other provinces (at matching pose fees). -/
def Hereditary (x : Button M Y) (δ : S.clock.Pigment → ℝ) (b : e.P.O.Fee) : Prop :=
  ∀ P u, Q.Depots d P u → (Q.atProvince d P u).Sound →
    ∀ c, P.O.Live δ c → c ∘ P.site s.q = b ∘ e.P.site s.q →
      (Q.atProvince d P u).annual.License x P.O.native 0 δ c

structure Crew (δ : S.clock.Pigment → ℝ) (C : Button M Y → e.P.O.Fee → Prop) : Prop where
  fits : ∀ᶠ i in r.U.f, (Y i).Fits (wing r s d).F
  white : ∃ w, (wing r s d).F.White w ∧ (Q.unary d).annual.ink w = δ
  live {x b} : C x b → e.P.O.Live δ b
  license {x b} : C x b → (Q.unary d).annual.License x e.P.O.native 0 δ b
  hereditary {x b} : C x b → Q.Hereditary d x δ b
  raise {x b c} : C x b → e.P.O.Live δ c → b ≤ c →
    ∃ y, (Q.unary d).annual.Beats x y ∧ C y c

/-- A licensed unary move along the spire. -/
def Agent (x : Button M Y) (δ : S.clock.Pigment → ℝ) (b : e.P.O.Fee) : Prop :=
  Q.Bearer d x δ b ∨ ∃ C, Q.Crew d δ C ∧ C x b

variable {Q d} {x : Button M Y} {δ : S.clock.Pigment → ℝ} {b : e.P.O.Fee}

lemma Bearer.agent (g : Q.Bearer d x δ b) : Q.Agent d x δ b := .inl g

lemma Crew.agent {C} (g : Q.Crew d δ C) (h : C x b) : Q.Agent d x δ b :=
  .inr ⟨C,g,h⟩

namespace Agent
variable (g : Q.Agent d x δ b)
include g

lemma fits : ∀ᶠ i in r.U.f, (Y i).Fits (wing r s d).F :=
  g.elim (·.steady.fits) (fun ⟨_,k,_⟩ => k.fits)

lemma white : ∃ w, (wing r s d).F.White w ∧ (Q.unary d).annual.ink w = δ :=
  g.elim (·.white) (fun ⟨_,k,_⟩ => k.white)

lemma live : e.P.O.Live δ b :=
  g.elim (·.live) (fun ⟨_,k,h⟩ => k.live h)

lemma valid : e.P.O.Valid b := g.live.valid

lemma slots :
    ∀ᶠ i in r.U.f, (Y i).onSlots {s.slot d} = Y i :=
  slots_of_fits g.fits

lemma license (sound : (Q.unary d).Sound) :
    (Q.unary d).annual.License x e.P.O.native 0 δ b :=
  g.elim (·.license sound) (fun ⟨_,k,h⟩ => k.license h)

lemma raise [CouponKit.{1}]
    (good : (Q.unary d).Good) (sound : (Q.unary d).Sound)
    {c} (hc : e.P.O.Live δ c) (le : b ≤ c) :
    ∃ y, (Q.unary d).annual.Beats x y ∧ Q.Agent d y δ c := by
  rcases g with g | ⟨_,k,h⟩
  · obtain ⟨y,p,f⟩ := g.raise good sound hc le
    exact ⟨y,p,f.agent⟩
  · obtain ⟨y,p,f⟩ := k.raise h hc le
    exact ⟨y,p,k.agent f⟩

end Agent

lemma exists_agent [CouponKit.{1}]
    (good : (Q.unary d).Good) (sound : (Q.unary d).Sound)
    {w : Qty} (hw : (wing r s d).F.White w)
    (step : Steps (wing r s d) w Y)
    (hb : e.P.O.Live ((Q.unary d).annual.ink w) b) :
    ∃ x : Button M Y, Q.Agent d x ((Q.unary d).annual.ink w) b :=
  (exists_bearer good sound hw step hb).imp fun _ h => h.agent

end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
