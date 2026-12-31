module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Royal
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Physical pigment has its literal value
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


open Supply Finset Filter

variable {I : Type} {U : UFrame I} {x : Badge → Chip} {k : I → MicroLens}
  {A : Badges} {a : Badge}


namespace Dress.Ribbon

open Jet

variable {D : Dress}

lemma off (r : D.Ribbon U x k A) {b} (hb : b ∈ D.price) : b ∉ A :=
  fun h => disjoint_right.mp D.disjoint hb (r.sub h)

variable {Leg : Type} {c : ClockData Leg} (s : Schedule c)

private lemma expand {P : Reserve} (h : ∀ b ∈ D.keep, P b = (⊤ : WorkerSet)) :
    s.dab x P D.keep = ∑ t ∈ D.f, (fund x D.keep t).2 • c.ink (s.side t) (s.color t) := by
  simp only [fund,Prod.snd_sum,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have mem : b.col ∈ D.f := D.face ▸ mem_image_of_mem _ hb
  rw [sum_eq_single_of_mem b.col mem,h b hb,WorkerSet.width_top,mul_one,ite_eq_left rfl]
  · rfl
  · intro z hz n
    rw [ite_eq_right (Ne.symm n), Prod.snd_zero, zero_smul]

private lemma literal (t) : fund Badge.chip A t = diag (A.width t) := by
  rw [fund,Badges.width,map_sum]
  refine sum_congr rfl fun b hb => ?_
  unfold Badge.width
  split
  · rfl
  · exact (map_zero Jet.diag).symm

lemma dab (r : D.Ribbon U x k A)
    (P : Reserve) (h : ∀ b ∈ D.keep, P b = ⊤) :
    s.dab x P D.hull = s.dab Badge.chip P D.hull := by
  have : s.dab x P D.keep = s.dab Badge.chip P D.keep := by
    rw [expand s h, expand s h]
    refine sum_congr rfl fun t ht => ?_
    rw [r.fund_eq t ht, literal,D.width t ht]
  rw [Schedule.dab,Schedule.dab,Livery.hull,sum_union D.disjoint,sum_union D.disjoint]
  exact congrArg₂ (· + ·) this (sum_congr rfl fun b hb => by rw [r.price b hb])


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Study l I}

lemma wears (r : D.Ribbon s.U s.x s.k A)
    (j : Jet s.U s.x s.k D.a A) (face : D.f = s.f) :
    s.Wears D where
  face := face
  valid := s.climate.validX (D.hull_face.trans face).le r.jet.flight
  fastest := r.jet.fast
  wide i := j.even i _ r.fresh
  uniform i := fun _ hb => j.even i _ (r.off hb)
  price := r.price
  wide_chip := r.wide
  dab_top σ := r.dab σ ⊤ (fun _ _ => rfl)
  dab_reserve σ := r.dab σ D.reserve (fun _ h => ite_eq_right (disjoint_left.mp D.disjoint h))

end Dress.Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Point
