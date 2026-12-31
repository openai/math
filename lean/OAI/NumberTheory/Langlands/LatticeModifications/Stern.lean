module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Quilt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Manufacture
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Segment
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Branching matched annual wheel factories
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}

theorem PIT.Forge.Slow.base [U.CI] {P : (J → ℕ) → Prop} (h : Slow V P) (b : U.Branch V) :
    Slow U fun k => P (k ∘ b.base) := by
  obtain ⟨m,t,g⟩ := h
  have p (n : ℕ) : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, n ≤ m j :=
    b.eventually_iff.mp (t.eventually (eventually_ge_atTop _))
  obtain ⟨k,w,v⟩ := U.diagonal p
  refine ⟨k,w,fun x t l => g _ (t.comp b.tendsto) (b.eventually_iff.mpr ?_)⟩
  filter_upwards [l,v] with i z r
  filter_upwards [r _ le_rfl,b.back i] with j r e
  simpa [e] using z.trans r

namespace Emission.Calendar

variable {K : Ac.{0}} [Tensor K] {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T}
variable {m : S.Records} {n : T.Records} {F : Face}

/-- Edict from a year's wharf with no guard. -/
@[instance_reducible]
def whist {D ι : Type} [AddCommGroup D] (x : Years K S) (m : S.Records)
    (U : UFrame I) (F : Face)
    (o : Orders (x.machine m) D) (h : Heading D ι) : Edict (x.machine m) D ι where
  toWharf := x.wharf m U F
  toOrders := o
  head := h

variable [Serre.Available.{0}]
variable {c : Calendar x b y}

theorem Match.pull {E : I → Tokens} (g : Forge.Reserve (m.station U F) E)
    (h : c.Match m n) : Forge.Reserve (n.station V F) (E ∘ b.base) := by
  obtain ⟨⟨i,u,v⟩,⟨j,w,t⟩⟩ := g.spare
  refine ⟨⟨?_,b.tendsto.eventually g.fits⟩,b.tendsto.eventually g.regular,
    .of_forall (fun _ _ _ => trivial),⟨i,u,b.tendsto.eventually v⟩,⟨j,w,b.tendsto.eventually t⟩⟩
  change ∀ᶠ j in V.f, E (b.base j) ⊆ (n.kit j).tokens
  filter_upwards [b.tendsto.eventually g.valid,h.tray] with j v e
  change E _ ⊆ (n j).tray.kit.tokens
  rw [e]
  exact v

variable {D D' ι ι' : Type} [AddCommGroup D] [AddCommGroup D']
variable {o : Orders (x.machine m) D} {f : Heading D ι}
variable {o' : Orders (y.machine n) D'} {f' : Heading D' ι'}
variable [PairMintLaw]
variable (h : c.Match m n) (st : c.Stable)
include h st

open Forge hiding make

private theorem Match.columns
    {P : Blueprint} {u : Rule x m} {v : Rule y n}
    {θ : ℚ →+ Entry I D} {ρ : ℚ →+ Entry J D'}
    {l : I → LoomPlan}
    (plan : LoomPlan.Sound l (m.station U F) (fun i => (x i).rolesTest))
    (stock : (make P u).Stocks (m.station U F) (.any _))
    (src : (make P u).Backs θ (whist x m U F o f))
    (dst : (make P v).Backs ρ (whist y n V F o' f'))
    (cb : c.Carries m n F P u v) (t : ℕ) :
    ∃ (s : (make P u).Box) (g : (make P v).Box),
      (make P u).Deploy θ (whist x m U F o f) s ∧
      (make P v).Deploy ρ (whist y n V F o' f') g ∧
      s.foot =ᶠ[U.f] (make P u).footprint l t F ∧
      g.foot =ᶠ[V.f] (make P u).footprint l t F ∘ b.base ∧
      ∀ᶠ i in U.f, ∀ hit, Grid.Matched ((c.day i).foot (m i) n hit).grade
        ((s i).frame ()) (fun j => (g j).frame ()) := by
  have x0 := deploy_slow plan stock src t
  have : U.CI := let ⟨k,u,_⟩ := x0; ⟨_,u⟩
  have r := footprint_reserve plan (make P u) t
  have y0 := dst.licenses (h.pull r)
  obtain ⟨k,_,xk,yk⟩ := (x0.and (Forge.Slow.base (U := U) y0 b)).exists
  obtain ⟨s,g,s0,g0,w,w',match0⟩ := h.capsules st cb xk.toReady
  exact ⟨s,g,⟨s0,src.axis,xk.license.congr
    (w.mono fun _ v => v.2.symm) (w.mono fun _ v => v.1.symm)⟩,
    ⟨g0,dst.axis,yk.congr (w'.mono fun _ v => v.2.symm) (w'.mono fun _ v => v.1.symm)⟩,
    w.mono (fun _ i => i.2),w'.mono (fun _ i => i.2),match0⟩

/-- Manufacture paired wheels through a Station calendar,
given that raw coupons carry over for the requested spokes.
Slow backing on both sides suffices, even if nonuniform in the
inventory used for that spoke. -/
theorem Match.pair
    {σ : Type} [Finite σ] {P : σ → Blueprint}
    {u : σ → Rule x m} {v : σ → Rule y n}
    {θ : σ → ℚ →+ Entry I D} {ρ : σ → ℚ →+ Entry J D'}
    (src : Factory (fun a => make (P a) (u a)) (whist x m U F o f) θ)
    (dst : ∀ a, (make (P a) (v a)).Backs (ρ a) (whist y n V F o' f'))
    (cb : ∀ a, c.Carries m n F (P a) (u a) (v a))
    (basic : (whist x m U F o f).Basic) :
    ∃ (l : Wheel fun a => make (P a) (u a)) (r : Wheel fun a => make (P a) (v a)),
      l.Ok (whist x m U F o f) θ ∧ r.Ok (whist y n V F o' f') ρ ∧
      ∀ᶠ i in U.f, ∀ hit, Atlas.Matched ((c.day i).foot (m i) n hit).grade
        (l.atlas.frame i ()) (fun j => r.atlas.frame j ()) := by
  obtain ⟨plan,q,_⟩ := fresh_plan basic.toBasic Usage.empty
  obtain ⟨t,inj⟩ := Countable.exists_injective_nat σ
  choose l r src dst s d mat using fun a =>
    h.columns st q (src.stocks a) (src.backs a) (dst a) (cb a) (t a)
  refine ⟨l,r,⟨src,?_⟩,⟨dst,?_⟩,?_⟩
  · intro a g ne
    change ∀ᶠ i in U.f, Disjoint ((l a).foot i) ((l g).foot i)
    filter_upwards [s a,s g,q.inj] with i α β h
    rw [α,β]
    exact (plan i).disjoint_foot h (inj.ne ne) _ _ _ _
  · intro a g ne
    change ∀ᶠ j in V.f, Disjoint ((r a).foot j) ((r g).foot j)
    filter_upwards [d a,d g,b.tendsto.eventually q.inj] with j α β h
    rw [α,β]
    exact (plan (b.base j)).disjoint_foot h (inj.ne ne) _ _ _ _
  filter_upwards [eventually_all.mpr mat] with i ok
  intro hit
  refine Atlas.Matched.of_axis ?_ (fun a => ok a hit)
  exact ⟨⟨(Pkt.unit (x i).bench.N PIT.Grade).idx,
    fun _ => ⟨0,_,_,((c.day i).foot (m i) n hit).lens.unit⟩⟩,rfl,.of_forall (fun _ => rfl)⟩

end Emission.Calendar

end OAI.NumberTheory.Langlands.LatticeModifications
