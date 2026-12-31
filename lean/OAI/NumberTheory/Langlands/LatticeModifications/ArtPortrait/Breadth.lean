module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.MarginPlan
public import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact

import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-! Wide enough radii cover all vertices. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

set_option backward.isDefEq.respectTransparency.types false in
lemma Tight.bound [PerfectRing A R.p] {a : Border R} {b : Wall.Badge S A} (h : Tight a b) :
    S.PoleBound b.pole a.size := by
  intro i
  apply (marked.piece_mem ..).mpr
  simpa using ((h i (S.profile i).word.length).trans (a.near _ _)).mono (a.room _)

lemma FramesAll.eclipse {a} (h : FramesAll S a) : S.Eclipses a := by
  intro K _ _ _ _ b
  obtain ⟨j,hj⟩ := h K b
  exact ⟨j,hj.bound⟩

lemma vertex_within (i : R.I) (x : S.pole i A) (t : ℕ) :
    Within (2 * (S.profile i).word.length) (x.val.v t) x.val.tgt := by
  by_cases h : (S.profile i).word.length ≤ t
  · rw [x.val.v_last t h]
  · exact ((x.val.within_v (fun _ _ _ ↦ latSpace.Edge.near) t).symm.trans
      (chain.near x.val)).mono (by omega)


private lemma pass {i} {a} [IsReduced A] (x : S.pole i A)
    (h : ∀ q, point x q ∈ marked.disc a) :
    (S.coreSub a i).mem x := by
  have r : Reduced (Spec A) := by
    intro B φ
    rw [show φ = (Spec A).map φ (𝟙 A) from (Category.id_comp φ).symm]
    exact ((Spec A).red _).map _ ((mem_red_iff _).mpr (fun _ ↦ trivial))
  have c : ClosedImm (S.coreSub a i).ι := marked.piece_closed
  obtain ⟨g,e⟩ := c.exists_lift r (ofPoint x) (by
    rw [range_ptMap_ofPoint]
    rintro _ ⟨q,rfl⟩
    exact h q)
  have w := congrArg (fun f : Spec A ⟶ S.pole i ↦ f.app (𝟙 A)) e
  change (g.app (𝟙 A)).1 = (S.pole i).map (𝟙 A) x at w
  rw [map_id] at w
  rw [← w]
  exact (g.app (𝟙 A)).2

open Filter

lemma wide [MarkCover R.p R.k R.n R.E] (S : Shape R) :
    ∀ᶠ a in atTop, FramesAll S a := by
  choose a ha using fun i ↦ MarkCover.cover (p := R.p) (k := R.k) R.σ (S.profile i).word
  let c i := 2 * (S.profile i).word.length + a i
  refine (eventually_ge_atTop (Finset.univ.sup c)).mono ?_
  intro r hr K _ _ _ _ b
  choose j hj using fun i ↦ ha i (point (b.pole.1 i) (default : PrimeSpectrum K))
  refine ⟨j,fun i t ↦ ?_⟩
  have := show IsReduced (CommAlgCat.of R.k K) from inferInstanceAs (IsReduced K)
  have m : (S.coreSub (a i) i).mem ((j • b).pole.1 i) := by
    rw [Wall.Badge.pole_smul]
    apply pass
    intro q
    rw [show (q : PrimeSpectrum K) = default from Subsingleton.elim ..]
    specialize hj i
    rw [ptMap_point] at hj
    exact hj
  exact ((vertex_within i _ _).trans ((marked.piece_mem ..).mp m)).mono
    ((Finset.le_sup (f := c) (Finset.mem_univ i)).trans hr)

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
