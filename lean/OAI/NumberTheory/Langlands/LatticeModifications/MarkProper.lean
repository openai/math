module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedBall
import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.OpenImm.PerfectionOpenSlice
import OAI.NumberTheory.Langlands.AG.Noetherian

/-!
# Properness and finiteness of marked families

By specialization diameter, marked images of any Chow test are bounded.
A minor subtlety is that the test itself need not be reduced; we
use the diameter bound inside each noetherian bounded piece to get
an open neighborhood with uniform radius.
-/
public section
noncomputable section
open CategoryTheory Set
namespace OAI.NumberTheory.Langlands.LatticeModifications.marked
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}


open TopologicalSpace

variable [ChowBM k] [ChowModelAPI k]

variable (p) in
include p in
private lemma generics (X : Space k) [Good X] :
    ∃ s : Set X.Pt, s.Finite ∧ ∀ x, ∃ y ∈ s, y ⤳ x := by
  obtain ⟨Y, _, m, h⟩ := good_model p X
  let i := ((PerfectEquiv.proj p Y).isHomeomorph.homeomorph _).symm.trans
    (h.isHomeomorph.homeomorph _)
  have : NoetherianScheme Y := ((QP.finiteType Y).comp
    (BaseStable.of_iso FiniteType (ptIso k).hom)).noetherian
  have := pt_quasiSober Y
  let S := irreducibleComponents Y.Pt
  have : Finite S := (NoetherianSpace.finite_irreducibleComponents).to_subtype
  choose g hg using fun z : S => QuasiSober.sober z.property.1
    (isClosed_of_mem_irreducibleComponents _ z.property)
  refine ⟨_, finite_range (i ∘ g), fun x => ?_⟩
  obtain ⟨x,rfl⟩ := i.surjective x
  let z : S := ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩
  exact ⟨_, mem_range_self z, ((hg z).specializes (mem_irreducibleComponent ..)).map i.continuous⟩

variable [Finite E] [MarkCover p k n E]

lemma bounded_good [Good X] (h : ∀ a, Good (bounded p k σ w a)) (f : X ⟶ marked p k σ w) :
    ∃ a, MapsBounded f a := by
  obtain ⟨a,ha⟩ : ∃ a, range (ptMap f) ⊆ disc a := by
    obtain ⟨s, hs, e⟩ := generics p X
    choose g hg using fun x => disc_exists (ptMap f x)
    obtain ⟨a,h⟩ := (hs.image g).bddAbove
    refine ⟨a, ?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,w⟩ := e x
    exact (w.map (continuous_ptMap f)).mem_closed disc_closed
      (disc_mono (h ⟨_,hy,rfl⟩) (hg _))
  obtain ⟨b,hb⟩ := reach (p := p) (k := k) (w := w) (σ := σ) a
  refine ⟨b, fun {A} x => ?_⟩
  obtain ⟨c,hc⟩ := piece_covers (f.app x)
  let i := bounded.ι p k σ w c
  let y : bounded p k σ w c A := ⟨_,hc⟩
  obtain ⟨s, hs, e⟩ := generics p (bounded p k σ w c)
  let U := (⋃ z ∈ s \ (ptMap i ⁻¹' disc b), closure {z})ᶜ
  have ho : IsOpen U := (hs.sdiff.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl
  have hy (q) : point y q ∈ U := by
    simp only [U, mem_compl_iff, mem_iUnion, not_exists]
    intro z hz hz'
    exact hz.2 (hb _ _ ((specializes_iff_mem_closure.mpr hz').map (continuous_ptMap i))
      (ha ⟨point x q, rfl⟩))
  let j := ((bounded p k σ w c).onSet U).ι
  have h : range (ptMap (j ≫ i)) ⊆ disc b := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨z,hz,r⟩ := e (ptMap j t)
    rw [ptMap_comp]
    apply (r.map (continuous_ptMap i)).mem_closed disc_closed
    by_contra h
    exact ((range_ptMap_onSet U).subset ⟨t,rfl⟩) (mem_biUnion (show z ∈ s \ _ from ⟨hz,h⟩)
      (specializes_iff_mem_closure.mp r))
  have := (openImm_onSet ho).perfectLocal p
  obtain ⟨g,hg⟩ := (piece_closed (a := b)).exists_lift
    (PerfectLocal.perfectPresentation p _).reduced _ h
  change (piece p k σ w b).mem ((j ≫ i).app ⟨y,hy⟩)
  rw [← hg]
  exact (g.app ⟨y,hy⟩).property

lemma markProper [Biv (Space k)] [FringeLaw p k n]
    (hw : ∀ w : List (Step n E), BProper (chain.src p k w)) :
    MarkProper p k n E where
  proper _ w _ := bounded_proper _ _ _ _ _ (hw w)
  mapsBounded {σ w T} ht f := by
    have := ht.rep.source
    exact bounded_good (fun a => (bounded_proper _ _ _ _ _ (hw w)).rep.source) f

end OAI.NumberTheory.Langlands.LatticeModifications.marked
