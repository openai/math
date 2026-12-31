module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Price
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# The specialization criterion in any common wire system

Instead of comparing in the donor, compare in a common
system lying over the horizontal one, still specializing
to the donor. For this take any annual representatives of
the desired join that already live in the common system.
At any positive price we get full representative-independence.

We include price formulas for Pearls.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Cuisine Tide Emission Anchor ArithmeticShtukas Choreo Pair.Illum Stamp
open Filter _root_.Topology

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S} {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ} {D : Daylight S}
  {I : Type} {U : UFrame I} {d : Deck U} {m : (P.seat.script.theme I).Records}

variable [Reamp.{0}]
variable (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)
  (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop)
  {Ω : Plaque S} {c : ℝ}


abbrev Reps := ∀ i, Sb (issued x y i)

abbrev gemBuoy := (joinedPearl h x y).toBuoy

variable (R : WireSys W.bg.N)

/-- Word cuts (in joint coordinates through our shipment). -/
abbrev Samples := ∀ i, W.bg.Cuts S R (word P m (gemBuoy h x y) i)

variable {R}

/-- Take negative with spectators and put on the pair. -/
abbrev wrap (p : Samples h x y R) (i) : R.op.pred (sourcePair x y i) :=
  let z := gemBuoy h x y
  R.op.pre (zipper h x y i)
    (R.op.ten.cyl (z.aux i)
      (R.op.ten.cyl (W.foundry.ribbon.v (word P m z i)) (R.toOp _ (p i))))

/-- Pull back by the tensor of the two issuances and go to the common system. -/
abbrev base (e : P.seat.sys.Emb R) (b : Reps x y) (i) : R.op.pred (sourcePair x y i) :=
  e.op ((model P).read ((issuePair x y i).pull (b i)))

variable {h x y}

lemma wrap_emb {R' : WireSys W.bg.N} (e : R.Emb R') (p : Samples h x y R) (i : I) :
    e.op (wrap h x y p i) = wrap h x y (fun i => e (p i)) i := by
  erw [e.op.app_pre,e.op.app_cyl,e.op.app_cyl]
  rfl

abbrev asLog (p : Samples h x y P.out.sys) : DomainLog P m (gemBuoy h x y) :=
  fun i => p i.1

variable [Serre.Available.{0}] [Lander.PrintedKit]

include ready key in
lemma like_wrap_iff (p q : Samples h x y P.out.sys) :
    Like U (wrap h x y p) (wrap h x y q) ↔
    Like U (develop P m (gemBuoy h x y) (asLog p))
      (develop P m (gemBuoy h x y) (asLog q)) := by
  obtain ⟨v,sq⟩ := squares h x y ready key
  exact tendsto_congr' (sq.mono fun _ s => pre_dist _ s.sourceIso.iso _ _)

variable [VelocityKit.{0}]

variable (h x y t j Ω) in
abbrev rightSample (p : Samples h x y P.out.sys) :=
  Earned P t θ j U m (gemBuoy h x y) Ω (asLog p)

section
include ready key

lemma stencil_iff_wrap (b : Reps x y) :
    P.Stencil t θ j U m h x y Ω (kernel x y b) ↔
    ∃ p, rightSample t j h x y Ω p ∧ Like U (base x y P.turn b) (wrap h x y p) :=
  (stencil_iff h x y ready key Ω b).trans ⟨
    fun ⟨p,earns,like⟩ => ⟨fun i => p ⟨i, ()⟩,earns,like⟩,
    fun ⟨p,earns,like⟩ => ⟨asLog p,earns,like⟩⟩

variable (price : priced P t U m (gemBuoy h x y) c)
include price

/-- Test with specific annual representatives. -/
lemma stencil_iff_fixed {p : Samples h x y P.out.sys} (ok : rightSample t j h x y Ω p)
    (b : Reps x y) :
    P.Stencil t θ j U m h x y Ω (kernel x y b) ↔ Like U (base x y P.turn b) (wrap h x y p) := by
  rw [stencil_iff_wrap ready key]
  refine ⟨fun ⟨q,ok',l⟩ => l.trans ((like_wrap_iff ready key _ _).mpr ?_), fun l => ⟨p,ok,l⟩⟩
  exact price.forward ok' ok

/-- If authentic, comparison detects any annual representatives. -/
theorem recover (pos : 0 < c) {b : Reps x y}
    (auth : P.Stencil t θ j U m h x y Ω (kernel x y b)) (p : Samples h x y P.out.sys)
    (l : Like U (base x y P.turn b) (wrap h x y p)) :
    rightSample t j h x y Ω p :=
  let ⟨_,ok,q⟩ := (stencil_iff_wrap ready key _).mp auth
  price.backward pos ok ((like_wrap_iff ready key _ _).mp (q.symm.trans l))

/-- Compare in a common system. -/
theorem compare_iff (e : P.seat.sys.Emb R) (g : R.Emb P.out.sys)
    (comm : g.comp e = P.turn) (p : Samples h x y R)
    (ok : rightSample t j h x y Ω (fun i => g (p i))) (b : Reps x y) :
    P.Stencil t θ j U m h x y Ω (kernel x y b) ↔
    Like U (base x y e b) (wrap h x y p) := by
  rw [stencil_iff_fixed ready key price ok,← comm]
  refine Like.compare fun i => ?_
  rw [← wrap_emb]
  exact g.op.dist_app _ _

end

/-! Price formulas. -/

omit [Serre.Available] [Lander.PrintedKit]

section

variable {f : Face} (w : Pearl P.playing U m f)

omit [VelocityKit] in
lemma pearl_mass :
    (Gig.Seat.series (P.role d m) θ.pair).EarnsMass w.toBuoy 1 := by
  rw [Stereo.Career.EarnsMass,w.marked]
  refine w.wave.mass.congr fun i => ?_
  congr 1
  exact PIT.weight_word ..

variable [SprintKit]
include ready key

lemma pearl_price
    (scene : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m) (sub : f ⊆ P.face) :
    priced P t U m w.toBuoy (1/P.vol^f.slots.card) :=
  scene.face_price rank ready key sub w.valid.focal (pearl_mass w)

end

variable [SprintKit]
variable (scene : P.Scene t θ j D) (rank : (P.pulp t).RankDeck θ.pair.face d m)
include ready key scene rank

variable (h x y) in
theorem pearl_priced : priced P t U m (gemBuoy h x y) (1/P.vol^2) :=
  scene.price rank ready key (joinedPearl h x y).valid.focal (pearl_mass (joinedPearl h x y))

variable (x) in
theorem left_price : priced P t U m x.toBuoy (1/P.vol) := by
  simpa only [scene.sky.pair.left,Finset.card_singleton,pow_one] using
    pearl_price ready key x scene rank (Finset.subset_union_left.trans rank.sub)

variable (y) in
theorem right_price : priced P t U m y.toBuoy (1/P.vol) := by
  simpa only [scene.sky.pair.right,Finset.card_singleton,pow_one] using
    pearl_price ready key y scene rank (Finset.subset_union_right.trans rank.sub)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
