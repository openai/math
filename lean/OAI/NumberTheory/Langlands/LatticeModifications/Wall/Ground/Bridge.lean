module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Core
import Mathlib.FieldTheory.PerfectClosure

/-! Evaluations along a perfected affine line. -/

public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
open AG Polynomial

variable (G : Ground) (K : Type) [Field K] [Algebra G.k K]

/-- Evaluations of a cylinder over the test field. -/
structure Bridge where
  ring : G.Alg
  ι : CommAlgCat.of G.k K ⟶ ring
  ev : K → (ring ⟶ CommAlgCat.of G.k K)
  ι_ev (a) : ι ≫ ev a = 𝟙 _
  t : G.Coord ring
  ev_zero : core.map G.p (ev 0) t = 0
  ev_one : core.map G.p (ev 1) t = 1
  const (f : ring) : (∀ a, ev a f = 0 ↔ ev 0 f = 0) → ev 0 f = ev 1 f

theorem bridge [IsAlgClosed K] : Nonempty (Bridge G K) := by
  let A := CommAlgCat.of G.k K
  let := ZeroCast.algebra G.k K G.p
  let : CharP K G.p := ZeroCast.charP (R := K) G.p
  let φ := PerfectClosure.of K[X] G.p
  let ι := φ.comp C
  let := (ι.comp (algebraMap G.k K)).toAlgebra
  let B := CommAlgCat.of G.k (PerfectClosure K[X] G.p)
  let e (a : K) := PerfectClosure.lift _ G.p K (evalRingHom a)
  have eq (a y) : e a (φ y) = y.eval a :=
    DFunLike.congr_fun ((PerfectClosure.lift _ G.p K).symm_apply_apply (evalRingHom a)) y
  have ec (a x) : e a (ι x) = x := (eq a (C x)).trans eval_C
  let ev (a : K) : B ⟶ A :=
    CommAlgCat.ofHom (⟨e a, fun _ ↦ ec a _⟩ : B →ₐ[G.k] K)
  let t : core G.p B := inv (core.proj G.p B) (φ X)
  have tev (a : K) : core.map G.p (ev a) t = inv (core.proj G.p A) a := by
    have c : inv (core.proj G.p B) ≫ core.map G.p (ev a) = ev a ≫ inv (core.proj G.p A) := by
      rw [← cancel_mono (core.proj G.p A)]
      simp [core.map_proj]
    exact (ConcreteCategory.congr_hom c (φ X)).trans
      (congrArg (inv (core.proj G.p A)) ((eq a X).trans eval_X))
  refine ⟨⟨B, CommAlgCat.ofHom (⟨ι, fun _ ↦ rfl⟩ : K →ₐ[G.k] B), ev,
    fun a ↦ by ext x; exact ec a x, t, (tev 0).trans (map_zero _),
    (tev 1).trans (map_one _), ?_⟩⟩
  intro f h
  by_cases h0 : ev 0 f = 0
  · exact h0.trans ((h 1).2 h0).symm
  obtain ⟨⟨n, y⟩, hy⟩ := PerfectClosure.mk_surjective _ _ f
  let σ := iterateFrobeniusEquiv K G.p n
  have eq' (a : K) : σ (ev a f) = y.eval a := by
    rw [← hy]
    change iterateFrobenius K G.p n (e a _) = _
    rw [← (e a).map_iterateFrobenius, iterateFrobenius_def, ← iterate_frobenius,
      PerfectClosure.iterate_frobenius_mk, eq]
  have d : y.degree = 0 := by
    by_contra ne
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root y ne
    exact h0 ((h a).1 (σ.injective ((eq' a).trans (ha.trans (map_zero _).symm))))
  apply σ.injective
  rw [eq', eq', eq_C_of_degree_le_zero d.le, eval_C, eval_C]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
