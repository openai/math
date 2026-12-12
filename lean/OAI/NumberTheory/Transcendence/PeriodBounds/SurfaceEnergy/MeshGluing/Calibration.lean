module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.SwitchEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.FixedHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.WeakCalculus.EdgeCharts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.FaceMatching
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.HolePlacement
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FaceSlicing

/-!
# Calibrating tokens, also for separate surfaces

Arbitrary profiles. Component argument with
`reads`, `pull_sum` (tiny fiber bookkeeping variant of `MeshGluing.Polish`).
Also need to isolate the components of a given subdivision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace Bobbin
universe u

variable {ι κ τ : Type}

namespace Slant

private def cut (t : Slant ι τ) (G : τ → Prop) (p : Subtype G → κ) :
    Slant κ (Subtype G) where
  host := p
  op := t.op ∘ Subtype.val
  origin := t.origin ∘ Subtype.val

variable {M : Mesh ι} {J : Mesh κ} {R : Mesh τ}

private lemma Facets.cut {t : Slant ι τ} (ht : t.Facets M R)
    {e : κ → ι} (h : J.Component M e) (G : τ → Prop) (p : Subtype G → κ)
    (he : ∀ j, e (p j) = t.host j.val) (hd : ∀ j k, t.host j = e k → G j) :
    ∃ N, (t.cut G p).Facets J N ∧ N.Component R Subtype.val ∧
      ∀ g, (t.cut G p).cloth (g ∘ e) = t.cloth g ∘ Subtype.val := by
  have twin (a : Edge τ) (ha : G a.1) : G (R.twin a).1 := by
    have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    obtain ⟨k,eq,_⟩ := h.rel_lift
      ((ht.via (R.side_mem a hz) (R.side_mem _ (one_sub_mem hz))).mp
        (.side (ht.closed.notMem _) hz)) _ (he ⟨a.1,ha⟩)
    exact hd _ k eq.symm
  obtain ⟨N,c⟩ := MeshCosts.submesh G twin
  refine ⟨N, {
    maps j := ht.maps _
    det j := ht.det _
    colors := ?_
    closed := c.closed ht.closed
    covers := ?_
    via := ?_
  }, c, ?_⟩
  · intro j
    rw [← c.neg, ht.colors, ← h.neg]
    exact congrArg (fun i => M.neg i ^^ t.mirror j.val) (he j).symm
  · intro k z hz
    obtain ⟨i,eq,hi⟩ := ht.covers (e k) z hz
    exact ⟨⟨i,hd i k eq⟩, h.inj ((he _).trans eq), hi⟩
  · intro i j z w hz hw
    rw [← c.rel_iff,ht.via hz hw, ← h.rel_iff]
    simp only [Slant.cut, he]
    rfl
  · intro g
    funext i z
    change tint _ ∘L g (e (p i)) _ ∘L _ = _
    rw [he]
    rfl

lemma layers {P : Mesh κ} {t : Slant (κ × Bool) τ}
    (ht : t.Facets (P.stack P.rev) R) (b : Bool) :
    ∃ N, (t.layer b).Facets (cond b P.rev P) N ∧
      N.Component R Subtype.val ∧
      ∀ g g', (t.layer b).cloth (cond b g' g) = t.cloth (doubled g g') ∘ Subtype.val := by
  obtain ⟨N,h,c,w⟩ := ht.cut (P.component_stack P.rev b) (fun j => (t.host j).2 = b)
    (t.layer b).host (fun j => Prod.ext rfl j.property.symm)
    (fun _ _ eq => congrArg Prod.snd eq)
  refine ⟨N,h,c,fun g g' => ?_⟩
  cases b <;> exact w (doubled g g')

lemma tiles {P : Mesh κ} {t : Slant (κ × Bool) τ}
    (ht : t.Facets P.split R) (i : κ) :
    ∃ N, (t.tile i).Facets (Mesh.pair (P.neg i)) N ∧
      N.Component R Subtype.val ∧
      ∀ g, (t.tile i).cloth (g ∘ Prod.mk i) = t.cloth g ∘ Subtype.val :=
  ht.cut (P.component_split i) _ (t.tile i).host (fun j => Prod.ext j.property.symm rfl)
    (fun _ _ eq => congrArg Prod.fst eq)

end Slant

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]

variable [Finite ι] {M : Mesh ι} {g : Cloth ι} {w : ℝ} {r : ι → ℂ → ℂ}

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : ι → ℂ → S} {P : ι → Port S}

lemma packed [FixedHoles] (hp : M.Realizes g p)
    (hs : ∀ i, Sits w (r i) (p i) (P i)) :
    Pack g w r M.neg := by
  intro i T _ _ _ κ _ N h q hq j neg eq
  exact FixedHoles.transfer hp hq neg.symm (eq ▸ eqOn_refl ..) (hs i)

lemma Pack.brew (h : Pack g w r M.neg) (hp : M.Realizes g p) :
    ∃ P : ι → Port S, ∀ i, Sits w (r i) (p i) (P i) :=
  Classical.skolem.mp fun i => h i hp rfl rfl

lemma fees [HolePlacement.{u}] [FixedHoles]
    (hp : M.Realizes g p) (hw : 0 < w) (hs : ∀ i, Sits w (r i) (p i) (P i))
    (a : ι → X) :
    Pack g w r M.neg ∧ token g w r a M = fee P a := by
  constructor
  · exact packed hp hs
  · have rule (p : ℝ → Prop) (e : p (fee P a)) (s : ∀ t, p t → t = fee P a) :
        Classical.epsilon p = fee P a := s _ (Classical.epsilon_spec ⟨_,e⟩)
    unfold token
    refine rule _ ⟨S,_,_,inferInstance,p,P,hp,hs,rfl⟩ ?_
    rintro _ ⟨T,_,_,_,q,Q,hq,ht,rfl⟩
    exact HolePlacement.fixed hq hp hw ht hs a

lemma Pack.make [MeshCosts.ConformalMeshes]
    (h : Pack g w r M.neg) (m : M.Closed) (hg : g.Smooth) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsSurface S) (p : ι → ℂ → S) (P : ι → Port S),
      M.Realizes g p ∧ (∀ i, Sits w (r i) (p i) (P i)) := by
  obtain ⟨S,_,_,_,p,hp⟩ := MeshCosts.ConformalMeshes.realize m hg
  obtain ⟨P,hs⟩ := h.brew hp
  exact ⟨S,_,_,inferInstance,p,P,hp,hs⟩

lemma blocks [MeshCosts.ConformalMeshes] [WeakCalculus.EdgeCharts] [Charge.{u}] [HolePlacement.{u}] [FixedHoles]
    (m : M.Closed) (hg : g.Smooth) (hw : 0 < w)
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)] {e : ∀ i, J i → ι}
    {N : ∀ i, Mesh (J i)}
    (hn : ∀ i, (N i).Component M (e i))
    (bij : Function.Bijective (fun x : Sigma J => e x.1 x.2)) (a : ι → X) :
    (Pack g w r M.neg ↔ ∀ i, Pack (g ∘ e i) w (r ∘ e i) (N i).neg) ∧
    (Pack g w r M.neg →
      token g w r a M =
        ∑' i, token (g ∘ e i) w (r ∘ e i) (a ∘ e i) (N i)) := by
  have sub (h : Pack g w r M.neg) (i) :
      Pack (g ∘ e i) w (r ∘ e i) (N i).neg := by
    intro j
    rw [← (hn i).neg]
    exact h (e i j)
  refine ⟨⟨sub, fun h j => ?_⟩, ?_⟩
  · obtain ⟨⟨i,k⟩,rfl⟩ := bij.2 j
    have hh := @h i k
    rw [← (hn _).neg] at hh
    exact @hh
  intro h
  obtain ⟨S,_,_,_,p,P,hp,hs⟩ := h.make m hg
  choose T top chart surf q Q hq ht using fun i =>
    (sub h i).make ((hn i).closed m)
      ⟨fun j => hg.contDiff (e i j), fun j => hg.pos (e i j)⟩
  have := hp.toPresents.compact
  have : ∀ i, CompactSpace (T i) := fun i => (hq i).toPresents.compact
  choose F mv _ hol using fun i => (hn i).map_hol (hq i) hp fun _ _ _ => rfl
  have reads (i) := reads (hq i).toPresents hp.toPresents hw (ht i) hs (hol i)
    (fun j _ hz => mv i j hz)
  have law := (Charge.for_fee (FixedHoles.legal hp.toPresents hw.le hs).1 X).pull_sum
    (d := 1) (fun i => (FixedHoles.legal (hq i).toPresents hw.le (ht i)).1) reads
  rw [(fees hp hw hs a).2, tsum_congr fun i => (fees (hq i) hw (ht i) (a ∘ e i)).2]
  symm
  have count (j : ι) : {x : Sigma J | e x.1 x.2 = j}.ncard = 1 := by
    change ((fun x : Sigma J => e x.1 x.2) ⁻¹' {j}).encard.toNat = 1
    rw [encard_preimage_of_bijective bij]
    simp
  simpa using law count a

end Bobbin
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
