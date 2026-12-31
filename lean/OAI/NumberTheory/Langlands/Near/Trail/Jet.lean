module

public import OAI.NumberTheory.Langlands.Near.Trail.Rail

/-!
# Horizontal jets and uniqueness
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

variable {m : ℕ}

omit [Group H] [TopologicalSpace H] in
lemma wave_zero (X : Panel p n I H) :
    wave 0 X = spin (zest p) X - X := by rw [wave_eq,pow_zero,one_smul]

structure Jet (T : Trail p n H) (u v : Bool) (m : ℕ) (X : Panel p n I H) : Prop where
  band : T.Band u v X
  fixed : T.Deep u v m (spin (zest p) X - X)

lemma Jet.one : T.Jet u u m (I:=I) 1 :=
  ⟨.one,by rw [map_one,sub_self]; exact .zero⟩

lemma Jet.sub (h : T.Jet u v m X) (g : T.Jet u v m Y) : T.Jet u v m (X-Y) :=
  ⟨h.band.sub g.band, by rw [map_sub,sub_sub_sub_comm]; exact h.fixed.sub g.fixed⟩

lemma Jet.smul (h : T.Jet u v m X) (a : Glass p I) : T.Jet u v m (a • X) :=
  ⟨h.band.smul _, by rw [map_smul,← smul_sub]; exact h.fixed.smul a⟩

lemma Jet.mul (h : T.Jet v w m X) (g : T.Jet u v m Y) : T.Jet u w m (X*Y) := by
  have b : T.Band v w (spin (zest p) X) := by simpa using h.fixed.band.add h.band
  refine ⟨h.band.mul g.band,?_⟩
  have d := (g.fixed.right b).add (h.fixed.left g.band)
  rw [mul_sub,sub_mul,sub_add_sub_cancel] at d
  rw [map_mul]
  exact d

lemma Jet.mono (h : T.Jet u v m X) {j : ℕ} (le : j ≤ m) : T.Jet u v j X :=
  ⟨h.band,h.fixed.mono le⟩

namespace Rail

variable (r : T.Rail I K)
include r

lemma kernel (h : T.Jet u v m X) (zero : eye X = 0) : T.Deep u v m X := by
  induction m with
  | zero => exact ⟨_,h.band,climb_zero _⟩
  | succ m ih =>
    obtain ⟨Y,b,e⟩ := ih (h.mono (Nat.le_succ _))
    rw [← e] at h zero ⊢
    have a := h.fixed
    rw [← wave_zero,wave_climb,zero_add] at a
    have d := r.unshift m 1 (b.wave r.spins _) a
    have ez : eye Y = 0 := by
      by_cases t : m = 0
      · rwa [t,climb_zero] at zero
      have c := d.eye_zero Nat.one_pos
      rw [eye_wave] at c
      exact (smul_eq_zero.mp c).resolve_left (r.gaps.integer m (Nat.pos_of_ne_zero t))
    exact (r.detect b ez m d).shift _

lemma compare (h : T.Jet u v m X) (g : T.Jet u v m Y) (e : eye X = eye Y) :
    T.Deep u v m (X-Y) :=
  r.kernel (h.sub g) (by rw [map_sub,e,sub_self])

lemma looping (h : T.Jet u v m X) {z} (hz : Looping z) :
    T.Deep u v m (spin z X - X) := by
  refine r.compare ⟨r.spins _ hz h.band,?_⟩ h (eye_spin ..)
  rw [spin_comm, ← map_sub]
  exact h.fixed.rotate r.spins hz

lemma correct (b : T.Band u v X) (f : T.Band u v Y)
    (e : climb m Y = wave 0 X) {a} (ea : (hue p I ^ m - 1) • a = eye Y) :
    ∃ Z, T.Band u v Z ∧ eye Z = a ∧ ‖Z‖ ≤ K * max ‖X‖ ‖a‖ ∧
      T.Jet u v (m+1) (X-climb m Z) := by
  obtain ⟨Z,g,c,d,n⟩ := r.solve f m ea
  refine ⟨_,g,c,n.trans ?_,b.sub (g.climb _),?_⟩
  · rw [← r.iso f m,e]
    exact mul_le_mul_of_nonneg_left (max_le_max (wave_le ..) le_rfl) r.pos.le
  · rw [← wave_zero,map_sub,wave_climb,zero_add,← e,← map_sub]
    exact d.shift _

lemma start (u v) (a : Mat n (Glass p I)) :
    ∃ X, T.Jet u v 1 X ∧ eye X = a := by
  obtain ⟨Y,b,e,_⟩ := r.raise u v a
  obtain ⟨Z,_,c,_,j⟩ := r.correct b (b.wave r.spins 0)
    (climb_zero _) (a:=0) (by simp [eye_wave])
  exact ⟨_,j,by rw [map_sub,e,climb_zero,c,sub_zero]⟩

end Rail
end Trail
end OAI.NumberTheory.Langlands.Near
