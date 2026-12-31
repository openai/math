module

public import OAI.NumberTheory.Langlands.Near.Trail.Jet

/-!
# Cyclotomic-style symmetries and the weight obstruction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands.FF NearDisc
open scoped Analysis.Langlands.MNA

variable {p n : ℕ} [Fact p.Prime] [Theory] {I : Region} [I.IsBounded]
  {H : Type} [Group H] [TopologicalSpace H]

namespace Trail

variable {T : Trail p n H} {u v w : Bool} {X Y : Panel p n I H} {K : ℝ}

variable {t : Glass p I} {d m : ℕ}

/-- One symmetry, playing the role of a Galois element. -/
structure Gust (T : Trail p n H) (t : Glass p I) where
  χ : Glass p I
  flow : Panel p n I H →+ Panel p n I H
  root : Mat n (Glass p I) → Mat n (Glass p I)
  band {u v : Bool} {X : Panel p n I H} : T.Band u v X → T.Band u v (flow X)
  root_flow X : eye (flow X) = root (eye X)
  root_center (d : ℕ) : root (t^d • 1) = χ^d • t^d • 1
  grow X : flow (t • X) = (χ*t) • flow X
  tall (m : ℕ) X : flow (climb m X) = climb m (flow X)
  bend : ∃ z, Looping z ∧ ∀ X, spin (zest p) (flow X) = flow (spin z X)

/-- Weight bound: no mod-t eigenline of weight d+1. -/
def Quiet (T : Trail p n H) (t : Glass p I) (d : ℕ) : Prop :=
  ∀ a, (∀ g : T.Gust t, ∃ b, g.root a - g.χ^(d+1) • a = t • b) → ∃ b, a = t • b

namespace Gust

lemma deep (g : T.Gust t) (h : T.Deep u v m X) :
    T.Deep u v m (g.flow X) := by
  obtain ⟨_,b,rfl⟩ := h
  rw [g.tall]
  exact (g.band b).deep _

end Gust

namespace Rail

variable (r : T.Rail I K)
include r

lemma windy (g : T.Gust t) (j : T.Jet u v m X) (e : eye X = t^d • 1) :
    T.Deep u v m (g.flow X - g.χ^d • X) := by
  refine r.compare ⟨g.band j.band,?_⟩ (j.smul _) ?_
  · obtain ⟨z,h,b⟩ := g.bend
    rw [b, ← map_sub]
    exact g.deep (r.looping j h)
  · rw [map_smul,g.root_flow,e,g.root_center]

lemma no_loss (q : T.Quiet t d) (hm : 0 < m)
    (j : T.Jet u v m X) (e : eye X = t^d • 1) (b : T.Band u v Y)
    (j' : T.Jet u v (m+1) (t • X - climb m Y)) :
    ∃ a, eye Y = t • a := by
  have e' : eye (t • X - climb m Y) = t^(d+1) • 1 := by
    rw [map_sub,map_smul,e,eye_climb hm,sub_zero,pow_succ',mul_smul]
  refine q _ fun g => ?_
  obtain ⟨W,w,pw⟩ := r.windy g j e
  let a := g.χ*t
  let D := a • W - (g.flow Y - g.χ^(d+1) • Y)
  have c : T.Deep u v (m+1) (climb m D) := by
    have h := r.windy g j' e'
    rw [map_sub,g.grow,g.tall,smul_sub,sub_sub_sub_comm] at h
    rw [map_sub,map_smul,map_sub,map_smul,pw,smul_sub]
    rw [← mul_smul, show a*g.χ^d = g.χ^(d+1)*t by unfold a; ring,mul_smul (g.χ^(d+1))]
    exact h
  have f := (r.unshift m 1 ((w.smul a).sub ((g.band b).sub (b.smul _))) c).eye_zero Nat.one_pos
  rw [map_sub,map_smul,map_sub,map_smul,g.root_flow, sub_eq_zero] at f
  refine ⟨g.χ • eye W, ?_⟩
  rw [← f,← mul_smul,mul_comm t]

lemma cleared (q : T.Quiet t d) (nt : t ≠ 0) (hm : 0 < m)
    (div : hue p I ^ m - 1 ∣ t)
    (j : T.Jet u v m X) (e : eye X = t^d • 1)
    (b : T.Band u v Y) (f : climb m Y = wave 0 X) :
    ∃ a, (hue p I ^ m - 1) • a = eye Y := by
  -- First lift an extra t times X by correction; always possible.
  obtain ⟨s,es⟩ := div
  have fx : climb m (t • Y) = wave 0 (t • X) := by
    rw [map_smul,f,wave_zero,wave_zero,map_smul,smul_sub]
  obtain ⟨Z,g,c,_,k⟩ := r.correct (j.band.smul t) (b.smul t) fx
    (a:=s • eye Y) (by rw [map_smul,es,mul_smul])
  -- Weight argument prevents the extra pole.
  obtain ⟨a,ha⟩ := r.no_loss q hm j e g k
  refine ⟨a,smul_right_injective _ nt ?_⟩
  dsimp only
  rw [smul_comm, ← ha,c,← mul_smul,← es]

end Rail
end Trail
end OAI.NumberTheory.Langlands.Near
