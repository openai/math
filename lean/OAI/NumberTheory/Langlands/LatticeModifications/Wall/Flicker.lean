module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rain.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}


open Space Topology


instance prism_perfect {G : Ground} (P : Prism G.k) : PerfectRing P.R G.p := by
  have : CharP P.K G.p := CharP.of_ringHom_of_ne_zero (algebraMap G.k P.K) _ G.prime.out.ne_zero
  exact inferInstanceAs (PerfectRing P.K G.p)


lemma ffQuot {A B : R.Alg} {φ : A ⟶ B} (hf : φ.hom.toRingHom.Flat)
    (hs : Function.Surjective (primeMap φ)) : IsQuotientMap (primeMap φ) :=
  PrimeSpectrum.isQuotientMap_of_generalizingMap hs hf.generalizingMap_comap

class Flicker (R : Roster) : Prop where
  ratio {S : Shape R} {A : R.Alg} [PerfectRing A R.p] (x : Inspector S A) (b : Badge S A)
      (e : x.x = b.data) :
    ∃ J : PrimeSpectrum A → R.JAll, Continuous J ∧ ∀ (P : Prism R.k) (φ : A ⟶ P.R),
      (b.map φ).inspector = J (primeMap φ P.star) • x.map φ

lemma Badge.same {A : R.Alg} [PerfectRing A R.p] {b c : Badge S A}
    (e : b.inspector = c.inspector) : b = c := by
  have m (s t : Inspector S A) (h : s = t) (i : R.I) (u v) :
      s.marker (𝟙 A) i u = t.marker (𝟙 A) i v := by cases h; rfl
  refine Badge.ext (congrArg Inspector.x e) (funext fun i => ?_)
  have f := m _ _ e i ⟨_, (b.mark i).map (𝟙 A)⟩ ⟨_, (c.mark i).map (𝟙 A)⟩
  change R.ratMap (𝟙 A) (b.g i) = R.ratMap (𝟙 A) (c.g i) at f
  simpa using f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
