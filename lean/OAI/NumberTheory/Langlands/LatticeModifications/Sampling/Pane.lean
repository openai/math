module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.EtaleVClosed
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Special affine charts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space _root_.CategoryTheory Filter

variable {k : Type} [Field k] {X : Space k}

structure Pane (X : Space k) where
  A : CommAlgCat.{0} k
  x : X A
  chart : PQPChart (ofPoint x)

namespace Pane

def range (p : Pane X) : Set X.Pt := Set.range (point p.x)

lemma isOpen_range (p : Pane X) : IsOpen p.range := by
  have h := p.chart.etale.smooth
  rw [range,← range_ptMap_ofPoint]
  exact (h.flat.isOpenMap h.locallyFinitePresentation).isOpen_range

lemma lifts (p : Pane X) {A : CommAlgCat.{0} k} [IsDomain A] [ValuationRing A]
    (v : VClosed A) (x : X A) (h : point x (IsLocalRing.closedPoint A) ∈ p.range) :
    ∃ f : p.A ⟶ A, X.map f p.x = x := by
  rw [range,← range_ptMap_ofPoint] at h
  obtain ⟨q,hq⟩ := h
  obtain ⟨f,hf,-⟩ := p.chart.etale.lift_vClosed v x q hq
  exact ⟨f,hf⟩

variable [ChartedAPI k]

lemma compact (hx : Charted X) : CompactSpace X.Pt := by
  obtain ⟨U,f,g,h⟩ := hx.atlas
  have := g.domain.qcSepScheme
  exact h.compactSpace (continuous_ptMap f)

lemma exists_pane (hx : Charted X) (t : X.Pt) : ∃ p : Pane X, t ∈ p.range := by
  obtain ⟨U,f,g,h⟩ := hx.atlas
  have := g.domain.qcSepScheme
  obtain ⟨t,rfl⟩ := h t
  obtain ⟨A,x,hx,a,rfl⟩ := IsScheme.exists_chart t
  refine ⟨⟨A,f.app x,g.domain.openImm hx,?_⟩,a,(ptMap_point ..).symm⟩
  rw [← ofPoint_comp]
  exact ChartedAPI.etale_comp (OpenImm.etale hx) g.etale

lemma compact_cover (hx : Charted X) {I : Type*} (p : I → Pane X)
    (h : ∀ t, ∃ i, t ∈ (p i).range) :
    ∃ n, ∃ q : Fin n → I, ∀ t, ∃ i, t ∈ (p (q i)).range := by
  have := compact hx
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _ (fun i => (p i).isOpen_range)
    (fun t _ => Set.mem_iUnion.mpr (h t))
  let e := Fintype.equivFin s
  refine ⟨_,fun i => (e.symm i).val,fun t => ?_⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
  exact ⟨e ⟨i,hi⟩,by simpa⟩

lemma uniform {I : Type*} {l : Filter I} (hx : Charted X)
    (g : I → ∀ {A}, X A → Prop)
    (h : ∀ {B} (y : X B), ∀ᶠ i in l, ∀ {A} (f : B ⟶ A), g i (X.map f y)) :
    ∀ᶠ i in l, ∀ {A} (x : X A), VClosed A → g i x := by
  obtain ⟨n,p,hp⟩ := compact_cover hx id (exists_pane hx)
  filter_upwards [eventually_all.mpr fun j => h (p j).x] with i hi A x v
  cases v
  obtain ⟨j,hj⟩ := hp (point x (IsLocalRing.closedPoint A))
  obtain ⟨f,rfl⟩ := (p j).lifts ⟨⟩ x hj
  exact hi j _

end Pane
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
