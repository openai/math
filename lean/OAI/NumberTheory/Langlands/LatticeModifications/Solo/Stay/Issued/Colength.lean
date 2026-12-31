module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued.Comparison
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.LatticeModifications.Sieve

/-!
# Colength of a kernel specializing to the negative of a word cut

We give formulas for both the one-Pearl and the Pearl-pair settings.
Unary conclusion includes existence of the limit;
there's no boundedness premise there on the word cuts.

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


section Transfers

omit [Reamp]

variable [Serre.Available.{0}]

lemma tendsto_dist (X : (plan P U).cat) (b b' : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => dist (b i) (b' i)) U.f
      (𝓝 (dist ((plan P U).sub X b) ((plan P U).sub X b'))) := by
  rw [Sb.dist_eq]
  exact (U.ranked_transfers _ |>.sbDist X b b').congr fun _ => (Sb.dist_eq ..).symm

lemma sub_eq_iff (X : (plan P U).cat) (b b' : ∀ i, Sb (X.rep i)) :
    (plan P U).sub X b = (plan P U).sub X b' ↔ Like U b b' :=
  dist_eq_zero.symm.trans ⟨fun h => by simpa only [Like,h] using tendsto_dist X b b',
    tendsto_nhds_unique (tendsto_dist X b b')⟩

lemma tendsto_colength (X : (plan P U).cat) (b : ∀ i, Sb (X.rep i)) :
    Tendsto (fun i => dist (b i) ⊤) U.f (𝓝 (len _ ((plan P U).sub X b).quot)) := by
  have h := tendsto_dist X b (fun _ => ⊤)
  rw [(plan P U).sub_top] at h
  have e : dist ((plan P U).sub X b) ⊤ = len _ ((plan P U).sub X b).quot := by
    change rdist _ _ = _
    rw [rdist_eq,sup_top_eq,inf_top_eq,← colength,gap_eq,top_sup_eq]
  rwa [e] at h

end Transfers

omit [Reamp] in
lemma negative_top {Y : W.bg.N.op} {Z} (v : Mor ((model P).wire Y) Z) :
    negative P v ⊤ = ⊤ := by
  rw [negative,Mor.pull_top]
  exact (specialize P).app_top

variable {z : Buoy I W.bg.N.op}

variable (t) in
abbrev wordCost (p : DomainLog P m z) (i : I) :=
  rk (p ⟨i, ()⟩) / unit P t m z i

lemma cost_top (p : DomainLog P m z) (i : I) :
    dist (develop P m z p i) ⊤ =
    wordCost t p i * (unit P t m z i * magnification P m z i) := by
  have eq : develop P m z (fun _ => ⊥) i = ⊤ := by
    dsimp only [develop,film]
    erw [WireSys.toOp_bot, TensorPP.cyl_top, TensorPP.cyl_top]
  rw [← eq,cost (t := t)]
  congr 1
  unfold bill wordCost
  congr 1
  change rdist (p ⟨i, ()⟩) ⊥ = _
  erw [rdist_eq,sup_bot_eq,inf_bot_eq,P.out.sys.rk_bot,sub_zero]

variable [Serre.Available.{0}]

private lemma transfer
    (X : (plan P U).cat) {Y : I → W.bg.N.op}
    (v : ∀ i, Mor ((model P).wire (Y i)) (X.rep i))
    (epic : ∀ᶠ i in U.f, (v i).Epic)
    (p : DomainLog P m z) (q : ∀ i, P.out.sys.op.pred (Y i))
    (b : ∀ i, Sb (X.rep i))
    (l : Like U (fun i => negative P (v i) (b i)) q)
    (same : ∀ᶠ i in U.f, dist (q i) ⊤ = dist (develop P m z p i) ⊤)
    (price : priced P t U m z c) (pos : 0 < c) :
    Tendsto (wordCost t p) U.f (𝓝 (len _ ((plan P U).sub X b).quot / c)) := by
  have g : Tendsto (fun i => dist (q i) ⊤) U.f (𝓝 (len _ ((plan P U).sub X b).quot)) := by
    refine (tendsto_colength X b).congr_dist
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ l)
    filter_upwards [epic] with i e
    rw [← negative_dist P _ e,negative_top,Real.dist_eq]
    exact abs_dist_sub_le ..

  refine (g.div price pos.ne').congr' ?_
  filter_upwards [same,Tendsto.eventually price (lt_mem_nhds pos)] with i e hi
  rw [Pi.div_apply,e,cost_top (t := t),mul_div_cancel_right₀ _ hi.ne']

theorem unary_colength {f : Face} (w : Pearl P.playing U m f)
    (epic : ∀ᶠ i in U.f, (issueOne w i).Epic)
    (price : priced P t U m w.toBuoy c) (pos : 0 < c)
    (p : DomainLog P m w.toBuoy) (b : ∀ i, Sb (wire w i))
    (l : Like U (fun i => negative P (issueOne w i) (b i)) (develop P m w.toBuoy p)) :
    Tendsto (wordCost t p) U.f (𝓝 (len _ ((plan P U).sub w.slate.full b).quot / c)) :=
  transfer _ _ epic _ _ _ l (.of_forall fun _ => rfl) price pos

include ready key in
theorem pair_colength [VelocityKit.{0}] [Lander.PrintedKit]
    (price : priced P t U m (gemBuoy h x y) c) (pos : 0 < c)
    (p : Samples h x y P.out.sys) (b : Reps x y)
    (auth : P.Stencil t θ j U m h x y Ω (kernel x y b)) (ok : rightSample t j h x y Ω p) :
    Tendsto (wordCost t (asLog p)) U.f (𝓝 (len _ (kernel x y b).quot / c)) := by
  obtain ⟨v,sq⟩ := squares h x y ready key
  refine transfer (skin x y) (issuePair x y) (sq.mono fun _ s => s.epic) _
    (wrap h x y p) b ((stencil_iff_fixed ready key price ok b).mp auth) ?_ price pos
  filter_upwards [sq] with i s
  have e := pre_dist P.out.sys.op s.sourceIso.iso (develop P m (gemBuoy h x y) (asLog p) i) ⊤
  rw [P.out.sys.op.pre_top] at e
  exact e

open Almanac

include ready key in
/-- Thus the length itself is priced. -/
theorem gift_colength [VelocityKit.{0}] [Lander.PrintedKit]
    (price : priced P t U m (gemBuoy h x y) c) (pos : 0 < c)
    {k : Sb (skin x y)} (auth : P.Stencil t θ j U m h x y Ω k) :
    len _ k.quot = rk ((actual P t θ j m (gemBuoy h x y)).gift (timing U) Ω) * c := by
  obtain ⟨b,rfl⟩ := kernel_surjective x y k
  obtain ⟨p,ok,-⟩ := (stencil_iff_wrap ready key _).mp auth
  rw [← div_eq_iff pos.ne']
  exact tendsto_nhds_unique (pair_colength h x y ready key price pos p b auth ok)
    (Tariff.Tracks.tendsto_rk ok)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Issued
