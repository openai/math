module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway.String
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Guide
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch.Draw
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Hull

/-!
# Width hitch: the wide-angle rule and the guide

A move ending at an actual venue poster works at sufficiently wide
angles (in the rate sense). Coordinate choices may be arbitrary; no
schedule hypothesis for this part. In particular no need to commit
to a common system of stations before constructing the move.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

open WireSys Emission Filter Rush

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X Y Z : WireSys B.N} [Reamp.{0}]
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z' : UFrame K}
variable (h : Hallway M g) (d : RankDress X.op M)
variable [Serre.Available.{0}]

/-- Guide for width hitches. Thus `Guide.Ready` is the `Done`
criterion at the route induced by the width crossing. -/
def guide {A : Type*} (w : ℝ → Look M Y) (go : A → X.Spec Y) :
    (h.hitch d w go).Guide where
  ok V m r := h.Baked d V (w ∘ r) (go ∘ m)
  feeds t m a a' := Baked.feeds a a' t.tendsto'
    (m.mono fun _ h => congrArg go h)

theorem visit_proper [RankQuotients.{0}] (w : ℝ → Look M Y) (e : X.Emb Y) :
    (h.visit d w e).Proper where
  permits _ x := ⟨e.spec.sp x, fun _ => facet_own _ _ _⟩
  works V := Tender.reel_works (Crystal.valid (crystal_emb V fun _ => e))

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.Hallway

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

open Filter WireSys

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N] {d : Podium B}

/-- At any issuer, passive specializations are crystal at infinity. -/
theorem crystal_special (t : Issuer d) {J : Type} {V : UFrame J}
    {s : J → Size} (a : Tendsto (fun j => (s j : ℝ)) V.f atTop) :
    Crystal V (fun j => t.tailor.special (s j)) :=
  Crystal.post (fun j => d.turn (s j)) <|
    Crystal.op_iff.mpr (fun _ _ => t.tendsto_issue_dist _ a (fun j => (s j).property) ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palace

open ArithmeticIntersections Arith Couture WireSys Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (p : Nat.Primes) (e : (W.B.prime p).Eval)
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

theorem crystal_poster {r : J → ℝ} (a : Tendsto r V.f atTop) :
    Crystal V (fun j => (W.poster p e (r j)).special) := by
  refine (W.windowIssuer p e).crystal_special (s := Cloud.normalize ∘ r)
    (a.congr' ?_)
  filter_upwards [a.eventually (eventually_gt_atTop (0 : ℝ))] with j hj
  rw [Function.comp_apply, Cloud.normalize_pos hj]

variable {X : WireSys W.bg.N} {b : U.Branch V}

/-- Absolute ingress: no initial-angle condition. -/
theorem clear_visit (g : X.Emb (W.act p e).outpost.sys)
    {r : J → ℝ} (a : b.Far r) :
    Route.Clear (fun _ _ => g.spec) b (W.poster p e ∘ r) :=
  Filter.Eventually.mono a fun _ i =>
    Crystal.pre (W.crystal_poster p e i) g.op

/-- Moving ingress: build a passive move first and then go wide.
The resulting clearance combines the two moves into a single route;
it does not compare any active output at a fixed width across
distinct actual venues. -/
theorem clear_after {c : V.Branch Z}
    {g : Route I J X (W.act p e).outpost.sys} (k : g.Real b)
    {r : K → ℝ} (a : c.Far r) :
    Route.Clear (fun i j => g i (c.base j)) (b.trans c) (W.poster p e ∘ r) :=
  Route.widen k _ (Filter.Eventually.mono a fun _ i => W.crystal_poster p e i)

end OAI.NumberTheory.Langlands.LatticeModifications.Palace
