module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Colength
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp.Shares.Deamp
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Recovering the join in horizontal word cuts

Given an authentic kernel, and attainment of the horizontal
wire system, we can recover a horizontal dual-orientation
representative of the join. We also get:

* It's literally inside the product of horizontal ordinary plans
  (via the word shipment).
* Annual representatives of the kernel which issue from that cut,
  in the sense of literal annual equality after pulling back.

As usual, literal annual statements are on good years
(almost everywhere along the Era ultrafilter).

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


open Almanac

abbrev Raw := Samples h x y P.seat.sys

abbrev ceiling : Raw h x y :=
  fun i => (shipment h x y i).freight S P.seat.sys
    (ordinary P m x.toBuoy i) (ordinary P m y.toBuoy i)

abbrev wrapped (p : Raw h x y) := wrap h x y p

abbrev preimages := base x y (.id _)

abbrev invoice (p : Raw h x y) : Reps x y :=
  fun i => (issuePair x y i).push ((model P).cut (wrapped h x y p i))

variable {h x y}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Reamp] in
private lemma pre_sup_iso {K : Ac.{0}} (R : RankPP K) {X Y} (e : IsoA X Y) (p q : R.pred Y) :
    R.pre e.hom (p ⊔ q) = R.pre e.hom p ⊔ R.pre e.hom q := by
  have eq (z) : R.pre e.hom z = R.map e.inv z := (R.map_hom e.symm _).symm
  rw [eq,eq,eq,R.map_sup]

section
variable {i : I} {v : Fusion h x y} (s : Square h x y v i)
include s

lemma wrap_inf (p q : Raw h x y) :
    wrapped h x y (p ⊓ q) i = wrapped h x y p i ⊔ wrapped h x y q i := by
  dsimp only [wrapped,wrap,Pi.inf_apply]
  erw [WireSys.toOp_inf, TensorPP.cyl_sup, TensorPP.cyl_sup]
  exact pre_sup_iso _ s.sourceIso.iso _ _

include ready

lemma wrap_ceiling :
    wrapped h x y (ceiling h x y) i = preimages x y (fun _ => ⊥) i := by
  apply P.turn.op.injective
  rw [wrapped,wrap_emb]
  change _ = negative P (issuePair x y i) ⊥
  rw [s.curb]
  dsimp only [ceiling,wrap,Shipment.freight,Shipment.load]
  erw [P.turn.app_map,P.turn.app_rect]
  exact s.rectangle ready _ _

lemma invoice_preimages (p : Raw h x y) :
    wrapped h x y (p ⊓ ceiling h x y) i = preimages x y (invoice h x y p) i := by
  rw [wrap_inf s,wrap_ceiling ready s]
  change _ ⊔ (model P).read ((issuePair x y i).pull ⊥) =
    (model P).read ((issuePair x y i).pull ((issuePair x y i).push _))
  erw [Mor.pull_bot,Mor.pull_push,(model P).read.app_sup,WireSys.Model.read_cut]
end

abbrev turned (p : Raw h x y) : Samples h x y P.out.sys := fun i => P.turn (p i)

variable [Serre.Available.{0}] [VelocityKit.{0}]
variable (price : priced P t U m (gemBuoy h x y) c) (pos : 0 < c) {k : Sb (skin x y)}
  (auth : P.Stencil t θ j U m h x y Ω k)
include price auth

include pos in
lemma some_raw [P.seat.sys.Attained] :
    ∃ p : Raw h x y, rightSample t j h x y Ω (turned p) := by
  rcases auth with ⟨_,_,_,earn,share⟩
  obtain ⟨p,e⟩ := share.exists_image
  exact ⟨p,price.backward pos earn (share.like ((shares_image _ p).mpr e))⟩

variable [Lander.PrintedKit]
include ready key

/-- Any representative in the horizontal system even yields a
representative of our kernel by pushforward. -/
lemma invoice_kernel (p : Raw h x y) (ok : rightSample t j h x y Ω (turned p)) :
    k = kernel x y (invoice h x y p) := by
  obtain ⟨b,rfl⟩ := kernel_surjective x y k
  have g : Like U (preimages x y b) (wrapped h x y p) :=
    (compare_iff ready key price (.id _) P.turn rfl p ok b).mp auth
  obtain ⟨_,sq⟩ := squares h x y ready key
  refine (sub_eq_iff _ _ _).mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ g)
  filter_upwards [sq] with i s
  change dist (b i) ((issuePair x y i).push _) ≤ _
  rw [← (model P).cut.dist_app]
  change _ ≤ dist ((model P).cut ((model P).read _)) _
  rw [WireSys.Model.cut_read]
  have le := (issuePair x y i).dist_push_le
    ((issuePair x y i).pull (b i)) ((model P).cut (wrapped h x y p i))
  rwa [s.epic.push_pull] at le

include pos

theorem horizontal [P.seat.sys.Attained] :
    ∃ (p : Raw h x y) (b : Reps x y),
      p ≤ ceiling h x y ∧ rightSample t j h x y Ω (turned p) ∧ kernel x y b = k ∧
      ∀ᶠ i in U.f, wrapped h x y p i = preimages x y b i := by
  obtain ⟨p,ok⟩ := some_raw price pos auth
  have eq := invoice_kernel ready key price auth p ok
  obtain ⟨_,sq⟩ := squares h x y ready key
  refine ⟨p ⊓ ceiling h x y, invoice h x y p, inf_le_right,?_,eq.symm,
    sq.mono fun _ s => invoice_preimages ready s p⟩
  rw [eq] at auth
  refine recover ready key price pos auth _ (tendsto_const_nhds.congr' ?_)
  filter_upwards [sq] with i s
  erw [← wrap_emb P.turn (p ⊓ ceiling h x y) i]
  change 0 = dist (P.turn.op (preimages x y _ i)) (P.turn.op (wrapped _ _ _ _ _))
  rw [invoice_preimages ready s,dist_self]

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
