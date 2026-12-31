module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dark

/-!
# Dichotomy of geometric inspectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {A : R.Alg}

def Mist (x : S.atlas ⊤ A) : Prop :=
  ¬ ∃ b : Badge S A, b.data = x

lemma Mist.dark {x} (h : Mist (S := S) x) (u : Inspector S A) (e : u.x = x) : Dark u :=
  fun ⟨b,f⟩ => h ⟨b,f.trans e⟩

lemma no_mist [Subsingleton R.I] {x : S.atlas ⊤ A} {i} (h : S.Markable x i) :
    ¬ Mist x := by
  have h' : ∀ j, S.Markable x j := fun j => Subsingleton.elim i j ▸ h
  exact fun f => f ⟨⟨x,_,fun j => (h' j).choose_spec⟩,rfl⟩

lemma bright [PerfectRing A R.p] (u : Inspector S A) (h : ¬ Dark u) :
    ∃ b : Badge S A, b.inspector = u := by
  obtain ⟨b,e⟩ := not_not.mp h
  have l (i) : S.Markable ((S.atlas ⊤).map (𝟙 A) u.x) i := by
    rw [Space.map_id,← e]
    exact ⟨_,b.mark i⟩
  refine ⟨⟨u.x,fun i => u.marker _ _ (l i),fun i => ?_⟩,?_⟩
  · simpa only [Space.map_id] using u.mark (𝟙 _) i (l i)
  · exact Inspector.ext rfl (fun f i _ _ => u.natural (𝟙 _) f f (Category.id_comp f) i _ _)

def Fog (x : S.atlas ⊤ A) : Prop :=
  ∀ ⦃B : R.Alg⦄ [PerfectRing B R.p] (f : A ⟶ B) (i),
    S.Markable ((S.atlas ⊤).map f x) i → Subsingleton B

private lemma rat_ss (h : Subsingleton A) : Subsingleton (R.RatGauge A) := by
  infer_instance

lemma Fog.uniq {u v : Inspector S A} (h : Fog u.x) (e : u.x = v.x) : u = v :=
  Inspector.ext e fun f i a _ => (rat_ss (h f i a)).allEq _ _

lemma Fog.inspector {x : S.atlas ⊤ A} (h : Fog x) :
    ∃ u : Inspector S A, u.x = x :=
  ⟨{ x
     marker := fun _ _ _ => 1
     mark := fun f i a => (rat_ss (h f i a)).allEq _ _
     natural := fun _ _ _ _ _ _ _ => map_one _ },rfl⟩

class ClearSky (R : Roster) : Prop where
  fog {S : Shape R} ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {x : S.atlas ⊤ (CommAlgCat.of R.k K)} (h : Mist x) : Fog x

variable [ClearSky R] {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]

lemma visible (x : S.atlas ⊤ (CommAlgCat.of R.k K)) :
    ∃ u : Inspector S (CommAlgCat.of R.k K), u.x = x := by
  by_cases h : Mist x
  · exact (ClearSky.fog h).inspector
  · obtain ⟨b,rfl⟩ := not_not.mp h
    exact ⟨b.inspector,rfl⟩

lemma Dark.uniq {u v : Inspector S (CommAlgCat.of R.k K)}
    (h : Dark u) (e : u.x = v.x) : u = v :=
  (ClearSky.fog h).uniq e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
