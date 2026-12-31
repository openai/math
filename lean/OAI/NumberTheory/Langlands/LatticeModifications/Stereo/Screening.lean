module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Competitor

/-!
Sampling actual performances, where row performances themselves give a competitor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply PIT Anchor Almanac Emission Cuisine.Tide
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {s : g.Shop}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}
  {A : Type} {D : UFrame A}
  {I' : A → Type} {U' : ∀ a, UFrame (I' a)}
  {J' : A → Type} {V' : ∀ a, UFrame (J' a)}

lemma Cost.rows {r : ℝ} {x : Sigma I' → ℝ} {rs : A → ℝ}
    (t : Tendsto rs D.f (𝓝 r))
    (h : ∀ᶠ a in D.f, Cost (U' a).f (fun i => x ⟨a,i⟩) (rs a)) :
    Cost (D.bind U').f x r := by
  refine Cost.of_ev fun s hs => ?_
  exact (h.and (t.eventually (gt_mem_nhds hs))).mono fun a ha => ha.1.ev ha.2

private lemma testCell {i : Type*} {P : i → Type*} [∀ j, SemilatticeInf (P j)]
    [∀ j, OrderTop (P j)] {Ω : Type*}
    (s : Finset Ω) (z : Ω → ∀ j, P j)
    {k : Type*} (r : k → i) :
    (fun l => s.inf z (r l)) = s.inf (fun m l => z m (r l)) := by
  funext l
  rw [Finset.inf_apply, Finset.inf_apply]

variable [GenericKit.{0}] [VelocityKit.{0}]
    {o : Outpost B} {l : S.Scope o.p} {e : S.QuakeShape}
    {b : Banner l e} {T : I → Terrain l (fun _ => e)}
    (π : (D.bind U').Reindex U)


private lemma victoryRows [U.CI] {w : I → ℝ} {r : I → Shipment}
    {c : Scene o S r w} {k : Plaque S → c.Target} {μ m : ℝ} {μ' m' : A → ℝ}
    (z : Plaque S → (c.comp π).Target)
    (h : Campaign (prospectus o b T r) U μ m c k)
    (hw : Tendsto w U.f atTop) (ok : (prospectus o b T r).Redeemed U μ)
    (t : Tendsto μ' D.f (𝓝 μ))
    (hs : ∀ᶠ a in D.f,
      Campaign (prospectus o b (T ∘ slice π a) (r ∘ slice π a))
        (U' a) (μ' a) (m' a) (c.comp (slice π a)) (fun Ω i => z Ω ⟨a,i⟩)) (Ω) :
    Charge (D.bind U').f (fun j => k Ω (π j)) (z Ω) 0 := by
  refine h.victory hw ok π.tendsto ?_ Ω
  constructor
  · intro x
    have tm : Tendsto m' D.f (𝓝 m) := by
      refine (rows_tendsto_iff _ ?_).mp
          (h.well.scalar.comp π.tendsto)
      exact hs.mono fun _ a => a.well.scalar
    exact Cost.rows ((t.mul_const _).mul tm) (hs.mono fun _ a => a.gross x)
  · intro x d hd
    refine Cost.rows tendsto_const_nhds ?_
    obtain ⟨δ,p,ne⟩ := hd.nears
    filter_upwards [hs, slice_eventually π ne] with a ha na
    exact ha.test x ⟨d.port, d.q, fun i => d.c (slice π a i)⟩
      ⟨⟨hd.reads,hd.fits,δ,p,na⟩,hd.inside⟩
  · intro x d
    refine Cost.rows tendsto_const_nhds (hs.mono fun a ha => ?_)
    change Charge _ (fun i => z x ⟨a,i⟩) (fun i => d.parts.inf z ⟨a,i⟩) 0
    rw [testCell]
    exact ha.split x d

variable [Serre.Available.{0}]

theorem slide (lamp : StepLamp s) : Slide s where
  back π ρ wider wide' := slideBack lamp π ρ wider wide'
  actual := by
    intro I A D U I' U' o l e K T b w f wide μ x π wider wide' μ' x'
      eng fees rows t qs both v vl Ω
    obtain ⟨tm,wd,ws⟩ := fees _ _ both (progress v vl)
    have := eng.runs.ci
    obtain ⟨m,play⟩ := eng.shows t wd v
    have ok := eng.redeemed (t := t.toSticker) ⟨wd,v.focal⟩
    let t' a := t.resize (slice π a) (qs a)
    let P := (K.radio t).table U
    choose k hk using fun m => P.surjective v.holds (x.k t m)
    refine ⟨k Ω,hk Ω,?_⟩
    let R (a) := ((K.row π a).radio (t' a)).table (U' a)
    have follow : ∀ᶠ a in D.f, ∃ m,
        Actual.Films.Plays ((K.row π a).footage (f.row π a) (t' a)) (U' a)
          ((K.row π a).offer (T ∘ slice π a) b (t' a).toSticker) (μ' a (qs a)) m
          ((x' a).k (t' a)) := by
      filter_upwards [rows,ws,vl] with a sh wd hv
      exact sh _ wd hv
    obtain ⟨ms,hm⟩ := follow.choice
    choose! zs hz using fun a (h : (t' a).Valid (K.row π a).lot) m =>
      (R a).surjective h.holds ((x' a).k (t' a) m)
    have e := (victoryRows (m' := ms) π
      (fun m j => zs j.1 m j.2) (play.campaign hk) eng.high ok tm
      (by
        filter_upwards [vl,hm] with a va h
        exact h.campaign (hz a va))
      Ω).tendsto
    refine (rows_tendsto_iff _ ?_).mp e
    filter_upwards [vl] with a va
    have cell := (R a).resonance va.holds (fun i => k Ω (slice π a i)) (zs a Ω)
    rw [hz a va Ω] at cell
    exact cell

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
