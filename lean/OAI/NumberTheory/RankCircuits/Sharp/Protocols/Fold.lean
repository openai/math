module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

variable {ι : K →+* F} {w : ℝ} {x : Batch P K}

theorem entropy_bound [Laws P] {t : Wing} (f : t.Fly ι w x)
    (big : 4 * HR.rad K ≤ exp w) :
    t.e x ≤ (w+1)/t.L := by
  have c := f.cubic.cap x.desk big
  rw [x.desk.H_inj x.inj,←lane_e] at c
  have e : x.e ≤ dimℚ K * (w+1) :=
    (le_of_mul_le_mul_left c (by lcash only)).trans
      (mul_le_mul_of_nonneg_left (by lcash only [big]) (by positivity))
  unfold Wing.e; lcash only [e]

namespace Kite

variable (k : Kite) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1)
include h

theorem ell :
    (k.wing u).b.ell - k.base.b.ell ≤ 4*k.r := by
  have d : k.drift u ≤ k.base.a * k.r := by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩]
    lcash only [h.1,h.2]
  have a : k.base.b.a / (k.wing u).b.a ≤ 1 + 2*k.r := by
    apply (div_le_iff₀ (by lcash only)).mpr
    have s := (k.wing u).fit.lower
    rw [k.a] at s
    cash only [s,d,(k.endpoints u).1]
  have b : (k.wing u).b.b / k.base.b.b ≤ 1 + 2*k.r := by
    apply (div_le_iff₀ (by lcash only)).mpr
    cash only [k.left,d,(k.endpoints u).2]
  unfold Band.ell
  lcash only [a,b]

theorem fold [Laws P] (f : (k.wing u).Fly ι w x)
    (big : 4 * HR.rad K ≤ exp w) :
    k.base.Fly ι w x ∧
    k.base.cost x ≤ (k.wing u).cost x + 16*k.r*(w+1) ∧
    k.base.deficit w x ≤ (k.wing u).deficit w x + 4*k.r := by
  refine ⟨f.narrow (k.high u),?_,?_⟩
  · have q : 0 ≤ (k.wing u).q - k.base.q ∧
        (k.wing u).q - k.base.q ≤ 16*k.r := by
      rw [Wing.q_eq,Wing.q_eq,k.m,k.L,←mul_sub]
      have r := k.bounds ⟨h.1,h.2.trans (by norm_num)⟩
      constructor <;> lcash only [r]
    have b : 0 ≤ w+1 := by lcash only [big]
    have e : k.base.e x ≤ w+1 :=
      (entropy_bound f big).trans (by lcash only [b])
    rw [Wing.cost,Wing.cost]
    change _ ≤ (k.base.h x - _ * k.base.e x) + _
    cash only [e,q,b]
  · suffices s : k.base.fuel K w - (k.wing u).fuel K w ≤ 4*k.r by
      rw [Wing.deficit,Wing.deficit]
      change _ ≤ (_ - k.base.e x) + _
      cash only [s]
    rw [Wing.fuel,Wing.fuel,k.L,k.m]
    have b : k.base.m * ((k.wing u).b.ell - k.base.b.ell) / dimℚ K / k.base.L ≤ 4*k.r := by
      lcash only [k.ell h]
    cash only [b]

end Kite
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
