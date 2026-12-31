module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Passage
import OAI.NumberTheory.Langlands.LatticeModifications.Crown.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Honor

/-!
# Conveyance

Through physical meters by glide to limiting strings.
Realize tell readings and fees simultaneously up the rig.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open Wall Filter _root_.Topology
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall.Day

variable {h : Hall u l} {d : h.Day}
  {X Y : d.D.Rig}

/-- Exact compatibility of physical readings. -/
private lemma exact_down (r : X.Arrow Y)
    (s : (h.g.scene h.g.base h.z).Strings) (b : d.D.A.D.Stone) (e) :
    Y.M.read Y.r d.D.stamp.t s b (r.transplant.fee e) =
      X.M.read X.r d.D.stamp.t s b e := by
  obtain ⟨y,hy,g,rfl,t,arr,eq⟩ := d.k.service d.fits r s b
  have cal := d.k.epoch.cal (d.D.stamp.active h.g h.g.base _ h.z d.fits) X
  rw [hy, r.eval_drop, ← eq, cal.read_spec g arr]
  rfl

private abbrev board (d : h.Day) (X : d.D.Rig) (x : Σ i, h.pose i) (e : X.Notes) :=
  h.G.glimpse (r := h.r) (a := h.A) rfl X e x

private lemma serve {ap n} (hp : d.Piano n ap) (r : X.Arrow Y) (s : h.sky) :
    ∀ᶠ x in s.f, ∃ (p : h.q.Pair) (z : Y.Fingers),
      NearPair p x.2 ∧ d.quote' z = board d Y x ∧
      (∀ e b, n.tells Y e b → d.quote' z e = b.height (wires p) (label p)) ∧
      (∀ (m : Panes h) c, m.Hit (d.θ*c) p → d.Aroma X m c x (r.drop z)) := by
  filter_upwards [s.tendsto.eventually (h.G.glides (a := h.A) rfl h.valid 1)] with x g
  obtain ⟨y,hg⟩ := g (h.G.sites (Finset.Subset.refl _) x.2)
  let p : h.q.Pair := y ()
  have near : NearPair p x.2 := ⟨congrFun hg.label.symm (),fun b => (hg.synch () b).symm⟩
  let := d.D.A.D.action
  obtain ⟨z,hz,w,hw,t,arr,eq⟩ :=
    d.k.service d.fits r (wires p) (d.D.A.D.plaques.diagram (label p))
  refine ⟨p,z,near,funext fun e => ?_, ?_,
    fun _ _ hit => ⟨p,near,hit,w,hw,_,t,arr,eq.symm⟩⟩
  · exact ((h.G.glimpse_glides (r := h.r) (a := h.A) rfl x.2 hg Y e).trans (hz e)).symm
  · intro e b tell
    refine (hz e).symm.trans ((hp.read tell ?_ _ _).trans ?_)
    · exact d.D.stamp.active h.g h.g.base _ h.z d.fits
    · exact (hp.valid tell).stoneHeight_diagram _ _

variable [Serre.Available.{0}]

private lemma tendsto_board (t : d.Tenor) (hx : d.k.on X) (Q) (s : h.sky) (e) :
    Tendsto (fun x => board d X x e) s.f (𝓝 (d.bill hx Q s e)) :=
  (t.proper X).fee_tends (w := h.G.watcher h.r.v) (hv := h.G.views)
    (L := (d.ward hx Q).L) e s

lemma transit (t : d.Tenor) {ap n} (hp : d.Piano n ap) : d.Passage n where
  down r hx hy Q s e := by
    refine tendsto_nhds_unique (tendsto_board t hy Q s _)
      ((tendsto_board t hx Q s _).congr' (.of_forall fun x => ?_))
    dsimp only [board, Rise.Guard.glimpse]
    exact (exact_down r _ _ e).symm
  steps r hy Q s U near := by
    have E : ∀ᶠ x in s.f, board d _ x ∈ U := (tendsto_pi_nhds.mpr (tendsto_board t hy Q s)) near
    filter_upwards [serve hp r s, E] with x hx mem
    obtain ⟨p,z,h,eq,rest⟩ := hx
    exact ⟨p,z,h,eq.symm ▸ mem,rest⟩

end Hall.Day
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
