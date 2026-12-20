module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Unimodular
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ball

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

private lemma clear_aux {F : Type*} [NormedField F] (a b : F) (t : ℝ) (ht : 1 ≤ t)
    (h : 2 ≤ t ∨ IsUltrametricDist F) :
    ∃ x y : F, ‖x‖ ≤ t ∧ ‖y‖ ≤ t ∧ a + (a*x+b)*y = 0 := by
  have u : 0 ≤ t := by linarith
  by_cases e : b = 0
  · exact ⟨1,-1,by simpa,by simpa, by rw [e]; ring⟩
  have eb : 0 < ‖b‖ := norm_pos_iff.mpr e
  by_cases ha : ‖a‖ ≤ t * ‖b‖
  · refine ⟨0,-a/b,by simpa,?_,by rw [mul_zero, zero_add, mul_div_cancel₀ _ e]; ring⟩
    rwa [norm_div, norm_neg, div_le_iff₀ eb]
  have eb' : ‖b‖ < ‖a‖ := lt_of_le_of_lt (le_mul_of_one_le_left eb.le ht) (lt_of_not_ge ha)
  have tri : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by simpa using norm_add_le (a+b) (-b)
  have ea : 0 < ‖a+b‖ := by linarith
  have ea' := norm_pos_iff.mp ea
  refine ⟨1,-a/(a+b),by simpa,?_,by rw [mul_one, mul_div_cancel₀ _ ea']; ring⟩
  rw [norm_div, norm_neg, div_le_iff₀ ea]
  rcases h with h|h
  · nlinarith
  · have ultra : ‖a‖ ≤ max ‖a+b‖ ‖b‖ := by
      simpa using IsUltrametricDist.norm_add_le_max (a+b) (-b)
    exact ((le_max_iff.mp ultra).resolve_right eb'.not_ge).trans
      (le_mul_of_one_le_left ea.le ht)

lemma Spot.iwasawa (v : Spot K (some p)) (g : GL2 v.F) :
    ∃ k ∈ v.ballG, (g*k).c = 0 := by
  obtain ⟨x,y,a,b,h⟩ := clear_aux g.c g.d 1 le_rfl (Or.inr inferInstance)
  exact ⟨_,v.ballG.mul_mem (upper_mem_ballG.mpr a) (lower_mem_ballG.mpr b),
    (GL.clear_iff ..).mpr h⟩

namespace B

private def radius (r : Row) : ℝ := if r = none then 2 else 1

private lemma clear (a b : B K r) :
    ∃ x y : B K r, ‖x‖ ≤ radius r ∧ ‖y‖ ≤ radius r ∧ a + (a*x+b)*y = 0 := by
  have t : 1 ≤ radius r := by unfold radius; split <;> norm_num
  choose X Y hx hy e using fun v : Spot K r =>
    clear_aux (v.read a) (v.read b) (radius r) t (by
      cases r
      · left; simp [radius]
      · right; infer_instance)
  obtain ⟨x,ex⟩ := spot_surjective X
  obtain ⟨y,ey⟩ := spot_surjective Y
  exact ⟨x,y,norm_le_spots.mpr (by simpa [ex]), norm_le_spots.mpr (by simpa [ey]),
    ext_spot (by simp [ex,ey,e])⟩

instance : GL.Pivot (B K r) where
  clear g := by
    obtain ⟨x,y,_,_,e⟩ := clear g.c g.d
    exact ⟨x,y,(GL.clear_iff ..).mpr e⟩

lemma iwasawa (g : GL2 (B K (some p))) :
    ∃ k ∈ ballG K (some p), (g*k).c = 0 := by
  obtain ⟨x,y,a,b,h⟩ := clear g.c g.d
  rw [ballG_some]
  simp only [radius, reduceCtorEq, ↓reduceIte] at a b
  refine ⟨_,?_,(GL.clear_iff ..).mpr h⟩
  exact mul_mem (by simpa) (by simpa)

end B

namespace Ade

private lemma clear :
    ∃ s : Set (Ade K), IsCompact s ∧
      ∀ g : GL2 (Ade K), ∃ x ∈ s, ∃ y ∈ s, (g * (upper x * lower y)).c = 0 := by
  let S (r) := Metric.closedBall (0 : B K r) (B.radius r)
  have late : ∀ᶠ r in cofinite, ∀ x ∈ S r, x ∈ B.int K r :=
    cofinite_row.mpr (Eventually.of_forall (by simp [S, Metric.mem_closedBall, B.radius]))
  refine ⟨_,compact_box S (fun _ => isCompact_closedBall ..) late, fun g => ?_⟩
  choose X Y hx hy e using fun r => B.clear (g.c r) (g.d r)
  have x (r) : X r ∈ S r := by simpa [S, Metric.mem_closedBall] using hx r
  have y (r) : Y r ∈ S r := by simpa [S, Metric.mem_closedBall] using hy r
  refine ⟨mk X (late.mono fun r h => h _ (x r)), fun r => ?_,
    mk Y (late.mono fun r h => h _ (y r)), fun r => ?_, ?_⟩
  · rw [mk_apply]; exact x r
  · rw [mk_apply]; exact y r
  · rw [GL.clear_iff]; exact ext (by simp [e])

instance : GL.Pivot (Ade K) where
  clear g := by
    obtain ⟨_,_,h⟩ := clear (K := K)
    obtain ⟨x,_,y,_,e⟩ := h g
    exact ⟨x,y,e⟩

lemma weak_iwasawa (K : Type) [Field K] [NumberField K] :
    ∃ s : Set (GL2 (Ade K)), IsCompact s ∧
      ∀ g, ∃ k ∈ s, (g*k).c = 0 := by
  obtain ⟨s,c,h⟩ := clear (K := K)
  refine ⟨_,(c.prod c).image (f := fun p => upper p.1 * lower p.2) (by fun_prop), fun g => ?_⟩
  obtain ⟨x,a,y,b,e⟩ := h g
  exact ⟨_, ⟨(x,y),⟨a,b⟩,rfl⟩, e⟩

end Ade

end OAI.NumberTheory.RankCircuits.LT
