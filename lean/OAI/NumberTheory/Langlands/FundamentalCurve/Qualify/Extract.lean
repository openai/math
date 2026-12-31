module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.AllTests.Tests
public import OAI.NumberTheory.Langlands.SeedAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.API
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.AllTests.Generate
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Eventual phase realization from code tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac
open Jet

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
variable {B : Base} [Ambient B.R]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

omit [BorelSpace G] [IsCompactLie G] in
theorem allTests_extend [TangentAPI] {M : PrimeMotion B.P G} (hv : M.Valid)
    (hd : IsCover B D)
    (h : ∀ A Y, Member D A Y → (B.R.ofN A).Rational Y →
      HasEstimate M (B.R.ofN A) (fun z => turn D A z Y)) :
    AllTests D M := by
  intro A Y hy ε he
  obtain ⟨X,hx,rx,xy⟩ := hy.code hd (show 0 < ε/3 by positivity)
  obtain ⟨c,hc,t⟩ := h A X hx rx (ε/3) (by positivity)
  refine ⟨c,hc, ?_⟩
  intro p hp e z j z' d pd le
  have := hv.places.spec hp
  have eq := e.dist_winDist (B.P.spec p) (B.R.ofN A) d
    (turn D A z Y) (turn D A z' Y) (turn D A z X) (turn D A z' X)
  rw [hy.dist_eq hx, hy.dist_eq hx, Real.dist_eq, abs_le] at eq
  linarith only [eq.2, xy, t p hp e z j pd le]

variable [VisibilityAPI] [MotionAPI] [TangentAPI] [Horizon.API]
  [B.Valid]
  {L : ℝ} {t : Tape B.P L}

theorem extract (read : ReadsAll B) (hd : IsCover B D) (ht : t.Valid)
    (co : t.uses ∈ cofinite) {ι : Type} {F : Filter ι} [F.NeBot] [CountableInterFilter F]
    {l : ι → t.Label G} (hl : ∀ᶠ i in F, (l i).Valid)
    (hs : ∀ᶠ i in F, (l i).Separation)
    (tests : ∀ A Y, Member D A Y → (B.R.ofN A).Rational Y →
      ∀ᶠ i in F, Tested (l i) (B.R.ofN A) (fun z => turn D A z Y)) :
    ∀ᶠ i in F, ∃ M : PrimeMotion B.P G,
      M.retained ∈ cofinite ∧ (l i).Phase M ∧ D ≤ M.D := by
  obtain ⟨Q,hq⟩ := VisibilityAPI.seed B D hd
  have tq : ∀ᶠ i in F, ∀ q ∈ Q, Tested (l i) q.C q.Y := by
    refine (eventually_countable_ball hq.countable).mpr fun q qq => ?_
    obtain ⟨A,Y,hy,ry,rfl⟩ := hq.member q qq
    exact tests A Y hy (Bundle.d_ne_bot.mp ry)
  let P := {p | p ∈ t.uses ∧ ThinStab Q B.P p}
  have cof : P ∈ cofinite := inter_mem co hq.thin
  have sub : P ⊆ t.uses := fun _ hp => hp.1
  filter_upwards [hl, hs, tq] with i v s t₀

  have choose_motion (p : Nat.Primes) : ∃ g : B.P.Eval p → G, Continuous g ∧
      (p ∈ P → (l i).LocalAt p g ∧ ∀ e, Stabilizes Q (B.P.spec p) e (pitch p (g e))) := by
    by_cases hp : p ∈ P
    · have := ht.places.spec hp.1
      obtain ⟨g,u,c,k⟩ := hq.extract (RecoveryAPI.recovery ht v) t₀ hp.1 hp.2
      exact ⟨g,c,fun _ => ⟨u,k⟩⟩
    · exact ⟨fun _ => 1, continuous_const, fun hp' => (hp hp').elim⟩
  choose g c hg using choose_motion
  let M : PrimeMotion B.P G := ⟨P,g⟩
  have hv : M.Valid := ⟨ht.places.mono sub, isSparse_of_finite cof, fun {p} _ => c p,
    fun p => (c p).measurable⟩
  have pre : (l i).PrePhase M := ⟨ht, hv, v, s, sub, fun hp => (hg _ hp).1⟩
  have h : AllTests D M := by
    refine allTests_extend hv hd ?_
    intro A Y hy ry
    obtain ⟨j,v',t',ty⟩ := (hl.and (tq.and (tests A Y hy ry))).exists
    have r := RecoveryAPI.recovery ht v'
    refine (r.estimate _ _ ty).hasEstimate sub ?_
    intro p hp
    have := ht.places.spec hp.1
    obtain ⟨g',u',_,k'⟩ := hq.extract r t' hp.1 hp.2
    have eq : M.h p = g' := funext fun e => hp.2.unique Q ((hg p hp).2 e) (k' e)
    exact eq.symm ▸ u'

  have hor := Horizon.API.generation pre (h.generate read hd hv cof)
  exact ⟨M,cof,⟨pre,hor⟩, h.le hv.places (read.reads M hv hor) hd⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
