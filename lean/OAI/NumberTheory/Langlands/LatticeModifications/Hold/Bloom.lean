module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Fixed width and mass for an active seat.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}

lemma sunny_white {w} (s : Sunny Y w) : Y.White w where
  supports := s.1
  nonneg i := by
    by_cases h : i ∈ Y
    · exact (s.2 i h).le
    · exact (s.1 _ h).symm.le
  positive i h := by
    obtain ⟨⟨i, j⟩, u, rfl⟩ := Finset.mem_image.mp h
    exact ⟨_, s.2 _ u⟩

lemma sunny_mul {w} (s : Sunny Y w) {t : ℚ} (p : 0 < t) : Sunny Y (t•w) := by
  refine ⟨fun i h => ?_, fun i h => mul_pos p (s.2 i h)⟩
  change t * w i = 0
  rw [s.1 i h, mul_zero]

lemma Ranks.eq {M : Machine I} {v : Grain M.N} {b} (k : Ranks U v b) : rank M U v.box = b := by
  apply Tendsto.limUnder_eq
  apply k.congr
  intro i; exact (weight_word ..).symm

namespace Rider
variable (c : Rider x U m Y)

structure Bloom (w : Qty) (b : ℝ) (v : c.V) : Prop where
  grown : c.hedge.Grown v
  width : c.width v = w
  sunny : Sunny Y w
  ranks : Ranks U v b

variable {c} {v : c.V} {w : Qty} {b : ℝ}

lemma Here.bloom (h : c.Here v) (k : Ranks U v b) : c.Bloom (c.width v) b v := ⟨h.1, rfl, h.2, k⟩

namespace Bloom
variable (h : c.Bloom w b v)
include h

lemma here : c.Here v := ⟨h.grown, h.width.symm ▸ h.sunny⟩
lemma white : Y.White (c.width v) := sunny_white h.here.2

lemma wave_test (r : c.Ready) {q} (pq : c.Pack q) (ok : Y.White (v.width + q.tag.width)) :
    Wave x U m Y (c.stack v q.box) (v.width + q.tag.width) (v.year + q.tag.year) (b * rank _ U q.box) := by
  rw [← h.ranks.eq]
  exact r.age.stack_wave r.mast h.grown pq ok

lemma wave (r : c.Ready) :
    Wave x U m Y (c.base v) w (v.year + c.y.year) b := by
  have a := h.wave_test r r.tester h.white
  change Wave _ _ _ _ _ (c.width v) _ (_ * rank _ U c.y.box) at a
  rwa [h.width, r.rank.eq, mul_one] at a
end Bloom

lemma Vacuum.iso [Serre.Available.{0}] {v v' : c.V} {f : Shoot c.M v v'}
    (a : c.Vacuum f) (r : c.Ready) (h : c.Here v) : (c.map f).IsIso := by
  have u := a.tests r.tester (sunny_white h.2)
  have e : (c.y.sheet ()).box = c.y.box := rfl
  rw [e] at u
  unfold Rider.map
  exact u

end Rider
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
