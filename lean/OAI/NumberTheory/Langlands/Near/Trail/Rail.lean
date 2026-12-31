module

public import OAI.NumberTheory.Langlands.Near.Spin

/-!
# Depth and the rail (soft axioms for integration)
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

/-- Order ≥ m, in the band. -/
def Deep (T : Trail p n H) (u v : Bool) (m : ℕ) (X : Panel p n I H) : Prop :=
  ∃ Z, T.Band u v Z ∧ climb m Z = X

lemma Band.deep (h : T.Band u v X) (m) : T.Deep u v m (Near.climb m X) :=
  ⟨X,h,rfl⟩

namespace Deep

variable {m k : ℕ}

lemma band (h : T.Deep u v m X) : T.Band u v X := by
  obtain ⟨_,b,rfl⟩ := h
  exact b.climb _

lemma mono (h : T.Deep u v m X) (e : k ≤ m) : T.Deep u v k X := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
  obtain ⟨Z,b,rfl⟩ := h
  rw [climb_add]
  exact (b.climb _).deep _

lemma eye_zero (h : T.Deep u v m X) (e : 0 < m) : eye X = 0 := by
  obtain ⟨_,_,rfl⟩ := h
  exact eye_climb e _

lemma zero : T.Deep u v m (I:=I) 0 :=
  ⟨_,Band.zero,map_zero _⟩

lemma add (h : T.Deep u v m X) (g : T.Deep u v m Y) : T.Deep u v m (X+Y) := by
  obtain ⟨_,b,rfl⟩ := h
  obtain ⟨_,d,rfl⟩ := g
  exact ⟨_,b.add d,map_add ..⟩

lemma sub (h : T.Deep u v m X) (g : T.Deep u v m Y) : T.Deep u v m (X-Y) := by
  obtain ⟨_,b,rfl⟩ := h
  obtain ⟨_,d,rfl⟩ := g
  exact ⟨_,b.sub d,map_sub ..⟩

lemma neg (h : T.Deep u v m X) : T.Deep u v m (-X) := by simpa using zero.sub h

lemma rev (h : T.Deep u v m (X-Y)) : T.Deep u v m (Y-X) := by simpa using h.neg

lemma smul (h : T.Deep u v m X) (a : Glass p I) : T.Deep u v m (a • X) := by
  obtain ⟨_,b,rfl⟩ := h
  exact ⟨_,b.smul _,map_smul ..⟩

lemma left (h : T.Deep v w m X) (g : T.Band u v Y) : T.Deep u w m (X*Y) := by
  obtain ⟨_,b,rfl⟩ := h
  rw [climb_mul]
  exact (b.mul g).deep _

lemma right (h : T.Deep u v m X) (g : T.Band v w Y) : T.Deep u w m (Y*X) := by
  obtain ⟨_,b,rfl⟩ := h
  rw [mul_climb]
  exact (g.mul b).deep _

lemma shift (h : T.Deep u v m X) (k) : T.Deep u v (k+m) (climb k X) := by
  obtain ⟨_,b,rfl⟩ := h
  rw [← climb_add]
  exact b.deep _

lemma rotate (h : T.Deep u v m X) (s : T.Spins I)
    {z} (hz : Looping z) : T.Deep u v m (spin z X) := by
  obtain ⟨_,b,rfl⟩ := h
  rw [spin_climb]
  exact ((s _ hz b).smul _).deep _

end Deep

structure Rail (T : Trail p n H) (I : Region) [I.IsBounded] (K : ℝ) : Prop where
  gaps : Gaps p I K
  spins : T.Spins I
  raise (u v : Bool) (a : Mat n (Glass p I)) :
    ∃ X, T.Band u v X ∧ eye X = a ∧ ‖X‖ ≤ ‖a‖
  iso {u v : Bool} {X : Panel p n I H} (h : T.Band u v X) (m : ℕ) : ‖climb m X‖ = ‖X‖
  detect {u v : Bool} {X : Panel p n I H} (h : T.Band u v X) (hz : eye X = 0) (k : ℕ) :
    T.Deep u v 1 (wave k X) → T.Deep u v 1 X
  solve_zero {u v : Bool} {X : Panel p n I H} (h : T.Band u v X) (hz : eye X = 0) (k : ℕ) :
    ∃ Y, T.Band u v Y ∧ eye Y = 0 ∧ T.Deep u v 1 (X - wave k Y) ∧ ‖Y‖ ≤ K*‖X‖

namespace Rail

open ArithmeticGeometry.Langlands

variable (r : T.Rail I K)
include r

lemma pos : 0 < K := zero_lt_one.trans_le r.gaps.large

lemma cancel (m) (h : T.Band u v X) (g : T.Band u v Y)
    (e : climb m X = climb m Y) : X = Y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← r.iso (h.sub g) m,map_sub,e,sub_self,norm_zero]

lemma unshift (m k) (h : T.Band u v X)
    (d : T.Deep u v (m+k) (climb m X)) : T.Deep u v k X := by
  obtain ⟨Z,b,e⟩ := d
  rw [climb_add] at e
  exact ⟨Z,b,r.cancel m (b.climb k) h e⟩

lemma solve (h : T.Band u v X) (k) {a}
    (e : (hue p I ^ k - 1) • a = eye X) :
    ∃ Y, T.Band u v Y ∧ eye Y = a ∧ T.Deep u v 1 (X - wave k Y) ∧
      ‖Y‖ ≤ K * max ‖X‖ ‖a‖ := by
  obtain ⟨Z,b,ez,zb⟩ := r.raise u v a
  obtain ⟨Y,c,ey,d,yb⟩ := r.solve_zero (h.sub (b.wave r.spins k))
    (by rw [map_sub,eye_wave,ez,e,sub_self]) k
  refine ⟨Z+Y,b.add c,by rw [map_add,ey,add_zero,ez], ?_, NA.add_le ?_ ?_⟩
  · rwa [map_add,← sub_sub]
  · exact (zb.trans (le_max_right ..)).trans
      (le_mul_of_one_le_left (by positivity) r.gaps.large)
  · exact yb.trans (mul_le_mul_of_nonneg_left
      (NA.sub_le (le_max_left ..) (((wave_le ..).trans zb).trans (le_max_right ..))) r.pos.le)

lemma eval_bound {m} (d : T.Deep u v m X) (t) :
    ‖see t X‖ ≤ ‖ice I t.1‖^m * ‖X‖ := by
  obtain ⟨Z,b,rfl⟩ := d
  rw [see_climb,r.iso b]
  exact (norm_smul_le ..).trans
    (mul_le_mul (norm_pow_le ..) (see_le ..) (norm_nonneg _) (by positivity))

end Rail
end Trail
end OAI.NumberTheory.Langlands.Near
