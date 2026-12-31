module

public import OAI.NumberTheory.Langlands.LMS.ScreenProof.Deck
public import OAI.NumberTheory.Langlands.LMS.MaxAPI
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Pricing synchronized ray quotes -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.ScreenProof

open EN _root_.Filter Topology

variable {C : Ac.{0}} [Tensor C] [Rows C] {A : Row C}
  {I : Type} {n : I → ℝ} {L : RefSite I → LMS C} {T : Fleet L}

lemma exists_fleet [TitsTheory.{0}] (L : RefSite I → LMS C) : Nonempty (Fleet L) :=
  ⟨fun p => Classical.choice (TitsTheory.exists_tits (L p))⟩

namespace Fleet.Deck

open Langlands

section
variable (q : T.Deck n) {G : LMS C} (e : ∀ p, G.Embedding (T p).space)

private lemma test (m : Test A) (p) :
    e p (m.eval G) = m.eval (T p).space := (e p).toSolar.map_test m

private def quotes : Quotes G where
  cap x c := q.cap (fun p => e p x) c
  split hx := by
    obtain ⟨m, rfl⟩ := hx.exists_test
    simp_rw [test e]
    exact q.split m
  mul hx hy := by
    simp_rw [Embedding.map_mul]
    exact q.mul hx hy

private def r (p) : G.Solar (L p) where
  toFun x := (T p).solar (e p x)
  dist_le x y := ((T p).solar.dist_le ..).trans_eq ((e p).dist_map ..)
  dist_zero x := ((T p).solar.dist_zero _).trans ((e p).dist_zero _)
  map_shift x t := by rw [Embedding.map_shift, Solar.map_shift]
  map_act f x := by rw [Embedding.map_act, Solar.map_act]
  map_sum h x y := by rw [Embedding.map_sum, Solar.map_sum]
  map_mul x y := by rw [Embedding.map_mul, Solar.map_mul]

variable [G.Cone]

private lemma eval (p) (x : G A) (t : ℝ) :
    r e p (dilate t x) = (T p).solar (dilate t (e p x)) :=
  congrArg _ (((e p).isometry _).dilate ((e p).map_zero _) t x)

private lemma cash (p) (x : G A) (z : L p A) :
    (r e p).J x z = (T p).solar.J (e p x) z := by
  simp [Solar.J, eval e, (e p).dist_zero]

private lemma balanced :
    (quotes q e).Balanced n (fun i => r e (.loc i)) := by
  intro A x m c hx hm s
  obtain ⟨u, rfl⟩ := hm.exists_test
  have key := (q.budget hx).upper u s
  simp_rw [cash, Solar.map_test]
  simpa only [Fleet.excess, ← test e u .gen,
    ((e .gen).isometry _).pairing ((e .gen).map_zero _)] using key

end

lemma run [SyncHull] [HaveMax.{0,0}] (q : T.Deck n) :
    ∃ E : Engine n L, ∀ {A} {x : T.Token A} {c}, q.cap x c →
      ∃ z : E.G A, E.ht.h z ≤ c ∧
        ∀ p t, E.r p (dilate t z) = (T p).solar (dilate t (x p)) := by
  obtain ⟨G, cone, e, he⟩ := SyncHull.get q
  have := (T .gen).pure q.pure
  have pure : G.Pure := by
    refine ⟨fun x hx => ((e .gen).toSolar.centered_iff x).mp
      (Pure.centered _ (((e .gen).rk_map _).trans hx))⟩
  obtain ⟨h, _, _, neutral, ok⟩ := HaveMax.neutral q.pos (q.balanced e)
  let E : Engine n L := {
    G := G
    r := r e
    ht := h
    cone := cone
    pure := pure
    neutral := neutral
    pos := q.pos
    star := fun x y => by
      simp_rw [eval e]
      rw [← (e .gen).dist_map x y]
      exact faithful ..
  }
  refine ⟨E, ?_⟩
  intro A x c hx
  obtain ⟨z, hz⟩ := he hx
  refine ⟨z, ok ?_, fun p t => by rw [← hz]; exact eval e ..⟩
  change q.cap (fun p => e p z) c
  simpa only [hz]

end Fleet.Deck
end OAI.NumberTheory.Langlands.LMS.ScreenProof
