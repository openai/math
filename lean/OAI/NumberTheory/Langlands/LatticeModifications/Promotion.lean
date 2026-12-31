module

public import OAI.NumberTheory.Langlands.LatticeModifications.DigitTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke

/-! # Corollaries for promoting cells -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  (s : Step n E)
  {t : A} {z : Rˣ} {x : Gauge n E R} {I : Ideal R}
  {L M : Coset n E A R}

local notation "ι" => algebraMap A R

/-- Given cell coordinates through one depth and agreement at input
through a higher depth, can lift coordinates to match output
through the higher depth. -/
lemma promote_stroke (hz : ι t = z.val)
    (jac : IsLocalHom (Ideal.Quotient.mk (I.comap ι)))
    (h : s.Modifies z L M)
    {J : Ideal R} (le : J ≤ I)
    (hL : Coset.Close J (Coset.mk A x) L)
    {u : s.UpperIdx → A}
    (hM : Coset.Close I (Coset.mk A (s.stroke z x u)) M) :
    ∃ v : s.UpperIdx → A,
      (∀ i, v i - u i ∈ I.comap ι) ∧
      Coset.Close J (Coset.mk A (s.stroke z x v)) M := by
  obtain ⟨f,hf,-⟩ := s.exists_stroke hz jac h (hL.mono le) hM
  obtain ⟨y,hy,hxy⟩ := hL.frame
  obtain ⟨c,e⟩ := hf y hy (hxy.mono le)
  refine ⟨_,c,?_⟩
  rw [← e]
  exact Coset.close_mk_of_congr (s.congr_stroke hxy (by simp))

lemma close_stroke_empty [IsEmpty s.UpperIdx] (hz : ι t = z.val)
    (h : s.Modifies z L M)
    (hL : Coset.Close I (Coset.mk A x) L) (u : s.UpperIdx → A) :
    Coset.Close I (Coset.mk A (s.stroke z x u)) M := by
  obtain ⟨y,rfl,hxy⟩ := hL.frame
  obtain ⟨a,rfl⟩ := (s.modifies_mk ..).mp h
  obtain ⟨e,he⟩ : ∃ e : s.Edge t, Edge.src e = a :=
    (Edge.exists_src_iff _).mpr (fun i => isEmptyElim i)
  rw [← he, s.mk_mul_edge hz, Subsingleton.elim u 0, stroke,
    upper_zero,map_one,mul_one]
  exact Coset.close_mk_of_congr (hxy.mul rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Step

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tag

open _root_.WittVector Tags

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]
  (t : Tag p K) {v h : ℝ}

local notation "J" => integralDepth p K
local notation "A" => WittVector p (unitBall K)

/-- Full criterion also for an offset x not assumed a priori through v:
subtract the tag part first. Here x already cleaned. -/
lemma radius_test (hh : 0 ≤ h) (hd : t.α - p ∈ J h)
    {x : A} (hx : x ∈ J v) {r : A} (hr : r ∈ J v)
    (c : A) :
    x - r * c ∈ J (v+h) ⊔ Ideal.span {t.α} ↔
    ‖constantCoeff x - constantCoeff r * constantCoeff c‖ ≤ Real.exp (-(v+h)) := by
  rw [t.digit_test (show v ≤ v+h by simpa) (by simpa using hd)
    (sub_mem hx ((J v).mul_mem_right _ hr)),map_sub,map_mul]

lemma radius_mul (hh : 0 ≤ h) (hd : t.α - p ∈ J h)
    {r : A} (hr : r ∈ J v)
    (he : ‖constantCoeff r‖ = Real.exp (-v))
    (c : A) :
    r * c ∈ J (v+h) ⊔ Ideal.span {t.α} ↔
    ‖constantCoeff c‖ ≤ Real.exp (-h) := by
  have mul (x y : unitBall K) : ‖x * y‖ = ‖x‖ * ‖y‖ := norm_mul (x:K) y
  rw [t.digit_test (show v ≤ v+h by simpa) (by simpa using hd)
    ((J v).mul_mem_right _ hr), map_mul, mul,he,neg_add, Real.exp_add,
    mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma exists_radius (hh : 0 ≤ h) (hd : t.α - p ∈ J h)
    {r : A} (hr : r ∈ J v)
    (he : ‖constantCoeff r‖ = Real.exp (-v))
    {x : A} (hx : x ∈ J v ⊔ Ideal.span {t.α}) :
    ∃ c : unitBall K,
      x - r * teichmuller p c ∈ J (v+h) ⊔ Ideal.span {t.α} := by
  obtain ⟨y,hy,a,ha,rfl⟩ := Submodule.mem_sup.mp hx
  have hr0 : 0 < ‖((constantCoeff r : unitBall K) : K)‖ := he.symm ▸ Real.exp_pos _
  let c : unitBall K :=
    ⟨((constantCoeff y : unitBall K) : K) / ((constantCoeff r : unitBall K) : K), by
      change ‖_ / _‖ ≤ 1
      rw [norm_div,div_le_one hr0]
      exact (constantCoeff_bound hy).trans_eq he.symm⟩
  have heq : constantCoeff r * c = constantCoeff y :=
    Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hr0))
  refine ⟨c,?_⟩
  rw [add_sub_right_comm]
  refine add_mem ((t.radius_test hh hd hy hr _).mpr ?_) (Submodule.mem_sup_right ha)
  rw [show constantCoeff (teichmuller p c) = c by simp, heq, sub_self,norm_zero]
  exact (Real.exp_pos _).le

end OAI.NumberTheory.Langlands.LatticeModifications.Tag
