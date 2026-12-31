module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dark

/-!
# Recut inspector correspondence respects *any* mark
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {A : R.Alg}

lemma Badge.inspector_injective [PerfectRing A R.p] :
    Function.Injective (Badge.inspector : Badge S A → _) := by
  intro b c e
  refine Badge.ext (congrArg Inspector.x e) ?_
  funext i
  have m (b : Badge S A) : S.Markable ((S.atlas ⊤).map (𝟙 A) b.inspector.x) i :=
    ⟨_, (b.mark i).map (𝟙 A)⟩
  have h (u v : Inspector S A) (e : u = v) hu hv :
      u.marker (𝟙 A) i hu = v.marker (𝟙 A) i hv := by subst v; rfl
  have p : R.ratMap (𝟙 A) (b.g i) = R.ratMap (𝟙 A) (c.g i) := h _ _ e (m b) (m c)
  simpa only [Ground.ratMap_id] using p

namespace Canal

lemma Paired.with_badge {c : Current S S'} {dot} (h : Paired c dot)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (b : Badge S (CommAlgCat.of R.k K)) {j} (e : c.star b.inspector j) :
    ∃ b', dot b' b ∧ j = b'.inspector := by
  obtain ⟨a, b', d, ab, jb⟩ | ⟨bad, _⟩ := h e
  · cases Badge.inspector_injective ab
    exact ⟨_, d, jb⟩
  · exact (bad ⟨b, rfl⟩).elim

end Canal
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
