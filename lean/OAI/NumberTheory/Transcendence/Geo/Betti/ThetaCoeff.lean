module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCoeff
public import OAI.NumberTheory.Transcendence.Geo.Betti.StdTheta

/-!
# Local orientation class and coefficient change
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {R S : Type} [CommRing R] [CommRing S]
  {i j k : ℤ} (σ : R →+* S)

lemma NearSupp.relPostH_cup {X U : Type} [TopologicalSpace X] [TopologicalSpace U]
    {s : Set X} {u : C(U, X)} (hu : NearSupp s u)
    (h : i+j=k) (x : cohom R U i) (y : subH R s j) :
    relPostH (subVal s) σ.toSemilinearMap k (hu.cup h x y) =
      hu.cup h (postH U σ.toSemilinearMap i x)
        (relPostH (subVal s) σ.toSemilinearMap j y) := by
  apply (hu.bijective S k).1
  rw [← relPostH_subPull, cup_spec, cup_spec, relPostH_relCupRightH, relPostH_subPull]

lemma postH_windClass (x : R) :
    postH ℂˣ σ.toSemilinearMap 1 (windClass x) = windClass (σ x) :=
  post_windClass σ.toAddMonoidHom x

open StdTheta

lemma relPostH_stdTheta (n : ℕ) :
    relPostH _ σ.toSemilinearMap _ (stdTheta R n) = stdTheta S n := by
  induction n with
  | zero =>
    apply (πH_isEmpty S (subVal (punct 0)) _).1
    rw [← postH_πH, πH_stdTheta_zero, πH_stdTheta_zero, postH_apply, Cx.Hom.H_reindexH]
    rw [post_constClass, show σ.toSemilinearMap.toAddMonoidHom 1 = 1 from map_one σ]
  | succ n ih =>
    rw [stdTheta_succ, stdTheta_succ S, stage, stage, relPostH_δH, postH_πH,
      NearSupp.relPostH_cup, postH_pullH, postH_windClass, map_one, relPostH_subPull, ih]

end OAI.NumberTheory.Transcendence.Betti
