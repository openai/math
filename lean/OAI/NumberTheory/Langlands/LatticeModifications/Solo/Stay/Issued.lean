module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.IssueSquare
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Sticker
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# Arithmetic reading on the issued pair

We give a criterion for `Stencil`, an Era-mask test on the
joint sticker, by specializing directly on the issued pair.
The key ingredient is the multiplication square.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued

open scoped Ac
open ArithmeticIntersections Arith Supply Stereo Filter Cuisine Tide Stamp Anchor ArithmeticShtukas Choreo Emission Pair.Illum Atrise

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

lemma pre_dist {C : Ac.{0}} (L : RankPP C)
    {X Y} (e : IsoA X Y) (p q : L.pred Y) :
    dist (L.pre e.hom p) (L.pre e.hom q) = dist p q := by
  refine le_antisymm (L.dist_pre ..) ?_
  simpa only [← L.pre_seq, e.inv_hom, L.pre_aid] using
    L.dist_pre e.inv (L.pre e.hom p) (L.pre e.hom q)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} (P : Stay W)
  {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I}
  (m : (P.seat.script.theme I).Records)

variable [Reamp.{0}] [Serre.Available.{0}]

variable {P m}
variable (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx) (y : Pearl P.playing U m θ.pair.fy)

/-- The Era subobject of the passive tensor, given representatives. -/
abbrev kernel (b : ∀ i, Sb (issued x y i)) :=
  (plan P U).sub (skin x y) b

lemma kernel_surjective : Function.Surjective (kernel x y) :=
  (plan P U).sub_surjective _

lemma represents (v : Fusion h x y) :
    (plan P U).map (skin x y) (joinedPearl h x y).slate.full (multiply h x y v) =
      jointWire h x y v := by
  exact (plan P U).map_seq (skin x y)
    (P.playing.via U (x.slate.tray ⊗ₒ y.slate.tray)) (joinedPearl h x y).slate.full
    (fun i => ((model P).wire.contract.mul
      (shot P m x.toBuoy i).cell (shot P m y.toBuoy i).cell).hom)
    (fun i => (model P).wire.contract.map ((P.playing.beam U i).map v))

section Distance
omit [Serre.Available]
variable {h x y} {v : Fusion h x y} {i : I}

lemma Square.distance (s : Square h x y v i) (b b' : Sb (issued x y i)) :
    dist (negative P (issuePair x y i) b) (negative P (issuePair x y i) b') = dist b b' := by
  exact negative_dist P _ s.epic b b'

lemma Square.pull (s : Square h x y v i) (b : Sb (issued x y i)) :
    P.out.sys.op.pre (zipper h x y i)
      (negative P (issueOne (joinedPearl h x y) i) ((multiply h x y v i).push b)) =
    negative P (issuePair x y i) b := by
  rw [negative, negative, ← (specialize P).app_pre]
  congr 1
  change ((model P).wire.map _).pull _ = _
  rw [← Mor.seq_pull, s.comm, Mor.seq_pull, s.targetIso.monic.pull_push]

end Distance

/-- The dent used to test accrual is represented by passive representatives
multiplied annually (then realized). -/
lemma dent_rep :
    ∃ v, JointYear h x y v ∧
    ∀ b, dent h x y (kernel x y b) =
      ((Stamp.radio P m (joinedPearl h x y).toBuoy).table U).vote
        (realize P m (joinedPearl h x y).toBuoy (fun i => (multiply h x y v i).push (b i))) := by
  obtain ⟨v,yr,eq⟩ := jointWire_eq h x y
  refine ⟨v,yr,?_⟩
  intro b
  erw [vote, (plan P U).sub_push (skin x y) (joinedPearl h x y).slate.full
    (multiply h x y v) b, represents,
    (P.playing.scales_see U).exact.sub_push, ← Mor.seq_push, eq]

theorem squares [Lander.PrintedKit]
    (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop) :
    ∃ v, ∀ᶠ i in U.f, Square h x y v i :=
  let ⟨v,yr,_⟩ := dent_rep h x y
  ⟨v,square ready key yr⟩

variable [VelocityKit.{0}]

/-- The specialization criterion. -/
def ReadsPair (t : Terrain P.l fun _ => a) (j : ℚ)
    (Ω : Plaque S) (b : ∀ i, Sb (issued x y i)) : Prop :=
  ∃ p, Earned P t θ j U m (joinedPearl h x y).toBuoy Ω p ∧
    Like U
      (fun i => negative P (issuePair x y i) (b i))
      (fun i => P.out.sys.op.pre (zipper h x y i)
        (develop P m (joinedPearl h x y).toBuoy p i))

/-- Sticker accrual on the product is equivalent to direct arithmetic
specialization on the issued pair, for *any* annual representatives. -/
theorem stencil_iff [Lander.PrintedKit]
    (ready : W.foundry.Ready) (key : P.seat.tailor.Key W.shop)
    (Ω : Plaque S) (b : ∀ i, Sb (issued x y i)) :
    P.Stencil t θ j U m h x y Ω (kernel x y b) ↔ ReadsPair h x y t j Ω b := by
  obtain ⟨v, yr, rep⟩ := dent_rep h x y
  rw [Stencil, rep, passive_sticker _ _ _ (ok _)]
  refine exists_congr (fun p => and_congr_right (fun _ => tendsto_congr' ?_))
  filter_upwards [square ready key yr] with i s
  rw [← s.pull]
  exact (pre_dist _ s.sourceIso.iso ..).symm

variable {d : Deck U} {C : Worth.Patch S} {r : (P.role d m).sheets}

/-- Link back to the K reading for pairing kernels:
the `cut` used e.g. in `ReadThrough.at_pearls` is *the*
subobject passing the stencil. -/
theorem stencil_iff_cut [Stock.StepLaw]
    (inert : P.playing.W.Inert)
    (v : P.Vouches t θ j U d m r C) (bond : P.Bond t θ j U d m r C)
    (high : (θ.high j).Wide (x.fare + y.fare)) (Ω b) :
    P.Stencil t θ j U m h x y (C.crop Ω) b ↔ b = x.cut y r Ω := by
  let e : Pair.Echo U P.playing.W := ⟨P.playing.scale, Stock.step U _ _⟩
  erw [v.stencil_iff bond high, ← (x.sync h inert bond.good e y high Ω).2]
  exact (P.playing.scales_see U).faithful_one.sub_inj

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
