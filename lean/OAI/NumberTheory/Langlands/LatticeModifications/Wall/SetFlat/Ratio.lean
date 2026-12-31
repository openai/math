module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SetFlat.Beams
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartStamp
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Ratio
import OAI.NumberTheory.Langlands.AG.Affine

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape MulOpposite Rain
variable {R : Roster} {S : Shape R} {D : Setting R} {r : Reed S} {A B : R.Alg}

namespace SetFlat

open Langlands

open Limits Topology

private lemma fillAt {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [Nonempty Z]
    {i : X → Y} {f : X → Z} (h : IsClosedEmbedding i) (hf : Continuous f) (p : Y) :
    ∃ g : Y → Z, ContinuousAt g p ∧ ∀ x, g (i x) = f x := by
  obtain ⟨z,ez⟩ : ∃ z, ∀ x, i x = p → f x = z := by
    by_cases e : ∃ x, i x = p
    · obtain ⟨x,rfl⟩ := e
      exact ⟨f x,fun _ e => congrArg f (h.injective e)⟩
    · exact ⟨Classical.ofNonempty,fun x k => (e ⟨x,k⟩).elim⟩
  classical
  let g y := if e : y ∈ Set.range i then f e.choose else z
  refine ⟨g,?_,fun x => ?_⟩
  · rw [ContinuousAt,tendsto_nhds]
    intro s hs k
    have kz : z ∈ s := by
      unfold g at k
      split at k
      · rename_i e; rwa [← ez _ e.choose_spec]
      · exact k
    have o := (h.isClosedMap _ ((hs.preimage hf).isClosed_compl)).isOpen_compl
    refine Filter.mem_of_superset (o.mem_nhds ?_) ?_
    · rintro ⟨x,n,e⟩
      exact n (show f x ∈ s from (ez x e).symm ▸ kz)
    · intro y hy
      change g y ∈ s
      unfold g
      split
      · rename_i e
        exact by_contradiction fun n => hy ⟨_,n,e.choose_spec⟩
      · exact kz
  · have w := Set.mem_range_self (f := i) x
    exact (dite_eq_left w).trans (congrArg f (h.injective w.choose_spec))

/-- Local ratio chart coordinate. -/
private lemma tintAlong (x y : Inspector S A) (e : x.x = y.x)
    (i : R.I) [PerfectRing B R.p] (g : A ⟶ B) (surj : Function.Surjective g)
    (h : S.Markable ((S.atlas ⊤).map g y.x) i)
    (sharp : ∀ (P : Prism R.k) (φ : A ⟶ P.R),
      S.Markable ((S.atlas ⊤).map φ y.x) i → ∃ ψ, g ≫ ψ = φ)
    (p : PrimeSpectrum A) :
    ∃ j : PrimeSpectrum A → R.J, ContinuousAt j p ∧
      ∀ (P : Prism R.k) (φ : A ⟶ P.R) k k',
        x.marker φ i k = R.ratConst _ (j (primeMap φ P.star)) * y.marker φ i k' := by
  have hx : S.Markable ((S.atlas ⊤).map g x.x) i := by rwa [e]
  have fix : R.ratF B (x.marker g i hx * (y.marker g i h)⁻¹) =
      x.marker g i hx * (y.marker g i h)⁻¹ := by
    rw [map_mul,map_inv]
    conv_rhs => rw [x.mark g i hx,y.mark g i h]
    rw [e,mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  obtain ⟨u,cu,eq⟩ := R.ratio_exists fix
  have cg : IsClosedEmbedding (primeMap g) :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ surj
  obtain ⟨j,cj,je⟩ := fillAt cg cu p
  refine ⟨j,cj,?_⟩
  intro P φ k k'
  obtain ⟨ψ,rfl⟩ := sharp P φ k'
  have := P.isField.isDomain
  rw [← x.natural _ _ _ rfl _ hx, ← y.natural _ _ _ rfl _ h,
    primeMap_comp,je]
  rw [← P.star_eq ⊥, ← eq ψ,map_mul,map_inv,inv_mul_cancel_right]

lemma tint (b : SetFlat S) [PerfectRing A R.p] (x : Inspector S A)
    (f : b.H ⟶ A) (e : x.x = (S.atlas ⊤).map f b.x) (p : PrimeSpectrum A) :
    ∃ j : PrimeSpectrum A → R.JAll, ContinuousAt j p ∧
      ∀ (P : Prism R.k) (φ : A ⟶ P.R),
        x.map φ = j (primeMap φ P.star) • b.inspector.map (f ≫ φ) := by
  let y := b.inspector.map f
  have coord (i : R.I) :
      ∃ j : PrimeSpectrum A → R.J, ContinuousAt j p ∧
        ∀ (P : Prism R.k) (φ : A ⟶ P.R) k k',
          x.marker φ i k = R.ratConst _ (j (primeMap φ P.star)) * y.marker φ i k' := by
    have := poPerfect (b.dye i).π f
    refine tintAlong x y e i (pushout.inr (b.dye i).π f)
      ((closedImm_spec _).mp (((closedImm_spec _).mpr (b.dye i).surj).base
        (IsPushout.of_hasPushout _ _).spec)) ?_ ?_ p
    · rw [show y.x = (S.atlas ⊤).map f b.x from rfl,← Space.map_comp]
      exact b.pulls _ _ pushout.condition
    · intro P φ k
      obtain ⟨t,w⟩ := (b.dye i).sharp (f ≫ φ) (by rw [Space.map_comp]; exact k)
      exact ⟨_,pushout.inr_desc _ _ w⟩
  choose j c v using coord
  refine ⟨fun q i => j i q,continuousAt_pi.mpr c,?_⟩
  intro P φ
  have yy : (y.map φ).x = (S.atlas ⊤).map (f ≫ φ) b.x := by rw [Space.map_comp]; rfl
  rw [Inspector.map_comp]
  refine b.inspector_eq P (f ≫ φ) (by rw [Inspector.map_x,e,Space.map_comp]) yy ?_
  intro i k k'
  change _ = R.ratConst _ (j i (primeMap φ P.star)) * (y.map φ).stamp i k'
  erw [Inspector.stamp_map,Inspector.stamp_map]
  exact v i P φ _ _

end SetFlat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
