module

public import OAI.NumberTheory.Langlands.Add
public import OAI.NumberTheory.Langlands.StairStripe

/-!
# Stair totals

Target and bonus book points used in the stair pair bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω : Type}

section Total
variable [Finite Ω]

/-- Optional common prefix bonus. -/
def stairFee (u v : ℝ) (P Q : Reading Ω) : BookPoint Ω :=
  (P.point.scale u).add (Q.point.scale v)

/-- Reference total of readings along a frame, in the line and column cases. -/
def StairSide.total (d : StairSide) (N : ℝ) (A B : Reading Ω) : BookPoint Ω :=
  match d with
  | .line => (A.point.scale (N-1)).add B.point
  | .col => A.point.add (B.point.scale (N-1))

namespace StairSide

variable {A B P Q : Reading Ω} {r N u v : ℝ} (d : StairSide)

theorem total_line_bot (hN : 1 ≤ N) :
    line.total N ⊥ B = B.point := by
  rw [total, Reading.point_bot, BookPoint.zero_scale (sub_nonneg.mpr hN), BookPoint.zero_add]

theorem total_col_bot :
    col.total N ⊥ B = B.point.scale (N-1) := by
  rw [total, Reading.point_bot, BookPoint.zero_add]

variable [Nonempty Ω]

theorem size_total_le (h : A ≤ B) (hN : 1 ≤ N) (hr : 0 ≤ r) :
    (d.total N A B).size r ≤ N * B.point.size r := by
  cases d
  · simpa only [total, BookPoint.scale_one, sub_add_cancel] using
      Reading.size_add h (sub_nonneg.mpr hN) zero_le_one hr
  · simpa only [total, BookPoint.scale_one, add_sub_cancel] using
      Reading.size_add h zero_le_one (sub_nonneg.mpr hN) hr

theorem joined_total_fee (hp : P ≤ Q) (hq : Q ≤ A) (ha : A ≤ B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hN : 1 ≤ N) :
    (d.total N A B).Joined (stairFee u v P Q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl⟩ := Reading.exists_page_four hp hq ha
  cases d <;>
    simp only [total, stairFee, ← Page.point_indicator,
      ← Page.point_smul _ _ hu, ← Page.point_smul _ _ hv,
      ← Page.point_smul _ _ (sub_nonneg.mpr hN), Page.add_point] <;>
    exact BookPoint.joined_point ..

theorem size_total_fee (hp : P ≤ Q) (hq : Q ≤ A) (ha : A ≤ B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hN : 1 ≤ N) (hr : 0 ≤ r) :
    ((d.total N A B).add ((stairFee u v P Q).scale N)).size r ≤
      N * (1 + u + v) * B.point.size r := by
  have hN' := zero_le_one.trans hN
  refine (((d.joined_total_fee hp hq ha hu hv hN).scale_right hN').size_add_le hr).trans ?_
  rw [BookPoint.size_scale _ hN']
  calc
    _ ≤ N * B.point.size r + N * ((u+v) * B.point.size r) :=
      add_le_add (d.size_total_le ha hN hr) <| mul_le_mul_of_nonneg_left
        ((Reading.size_add hp hu hv hr).trans (mul_le_mul_of_nonneg_left
          (Reading.size_mono (hq.trans ha) hr) (add_nonneg hu hv))) hN'
    _ = _ := by ring

end StairSide

theorem size_add_fee [Nonempty Ω] {P Q A : Reading Ω} {u v r : ℝ}
    (hp : P ≤ Q) (hq : Q ≤ A) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    (A.point.add (stairFee u v P Q)).size r ≤ (1 + u + v) * A.point.size r := by
  refine ((Reading.joined_add hp hq hu hv).symm.size_add_le hr).trans ?_
  rw [add_assoc, add_mul, one_mul]
  exact add_le_add_right ((Reading.size_add hp hu hv hr).trans
    (mul_le_mul_of_nonneg_left (Reading.size_mono hq hr) (add_nonneg hu hv))) _

end Total

namespace Stripe

theorem base_le_full {X : Type} (s : Stripe Ω X) : s.base ≤ s.full := by
  intro w v h
  exact ((s.full_same w v).mp h).1

theorem base_le_read {X : Type} [Finite X] (s : Stripe Ω X) (r : Reading X) : s.base ≤ s.read r := by
  intro w v h
  exact ((s.read_same r w v).mp h).1

theorem read_le_full {X : Type} [Finite X] (s : Stripe Ω X) (r : Reading X) : s.read r ≤ s.full := by
  intro w v h
  have h := (s.full_same w v).mp h
  exact (s.read_same r w v).mpr ⟨h.1, by rw [h.2]⟩

variable {κ ι R : Type} [CommRing R] [Finite R] [Finite κ] [Fintype ι]
variable (s : Stripe Ω (κ → ι → R)) (d : StairSide) (r : ι → R)

theorem base_le_along : s.base ≤ s.along d r := by
  cases d <;> exact s.base_le_read _

theorem along_le_full : s.along d r ≤ s.full := by
  cases d <;> exact s.read_le_full _

end Stripe

namespace Stair

variable {ι : Type} [Fintype ι] {P Q A B : Reading Ω} {h : ℝ}
variable (s : Stair ι P Q A B h) (d : StairSide) {u v : ℝ}

def fee (u v : ℝ) := u • s.p + v • s.q

theorem pre_fee (hu : 0 ≤ u) (hv : 0 ≤ v) : s.Pre (s.fee u v) :=
  (s.pre_p.smul hu).add (s.pre_q.smul hv)

theorem sum_mask :
    ∑ i, s.mask d i =
      match d with
      | .line => (Fintype.card ι - 1 : ℝ) • s.a + s.b
      | .col => s.a + (Fintype.card ι - 1 : ℝ) • s.b := by
  cases d <;>
    simp only [mask, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, sum_e, sub_smul, one_smul, Nat.cast_smul_eq_nsmul] <;> abel

theorem pre_sum_mask [Nonempty ι] : s.Pre (∑ i, s.mask d i) := by
  rw [s.sum_mask]
  have hN : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  cases d
  · exact (s.pre_a.smul (sub_nonneg.mpr hN)).add s.pre_b
  · exact s.pre_a.add (s.pre_b.smul (sub_nonneg.mpr hN))

theorem pre_sum [Nonempty ι] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.Pre (∑ i, (s.mask d i + s.fee u v)) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact (s.pre_sum_mask d).add ((s.pre_fee hu hv).smul (by positivity))

variable [Finite Ω]

theorem point_fee (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.page.point (s.fee u v) = stairFee u v P Q := by
  rw [fee, ← Page.add_point, Page.point_smul _ _ hu, Page.point_smul _ _ hv, p, q,
    Page.point_indicator, Page.point_indicator,
    show s.page.read s.pS = P from Reading.ext s.p_eq,
    show s.page.read s.qS = Q from Reading.ext s.q_eq]
  rfl

theorem point_sum_mask [Nonempty ι] :
    s.page.point (∑ i, s.mask d i) = d.total (Fintype.card ι) A B := by
  have hN : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [s.sum_mask]
  cases d <;>
    simp only [← Page.add_point, Page.point_smul _ _ (sub_nonneg.mpr hN),
      a, b, Page.point_indicator, StairSide.total,
      show s.page.read s.aS = A from Reading.ext s.a_eq,
      show s.page.read s.bS = B from Reading.ext s.b_eq]

theorem point_sum [Nonempty ι] (hu : 0 ≤ u) (hv : 0 ≤ v) :
    s.page.point (∑ i, (s.mask d i + s.fee u v)) =
      (d.total (Fintype.card ι) A B).add ((stairFee u v P Q).scale (Fintype.card ι)) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Page.add_point,
    Page.point_smul _ _ (Nat.cast_nonneg _), point_sum_mask, point_fee _ hu hv]

universe w

/-- Apply `Lands` with common fee. -/
theorem dist_fee [Nonempty Ω] {X : Type w} [MetricSpace X] [Zero X] [CAT0Cone X]
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    {R : Reading Ω} {i : ι} {cost : ℝ} (land : Lands.{w} s R.point (s.mask d i) cost)
    (hp : P ≤ Q) (hq : Q ≤ R) (T : Book Ω X)
    {t : s.D → ℝ} (ht : s.Pre t) :
    dist
      (coneAdd (T (R.point.add (stairFee u v P Q))) (T (s.page.point (s.slope + t))))
      (T (s.page.point (s.mask d i + s.fee u v + (s.slope + t)))) ^ 2 ≤ T.rate * cost := by
  have j : R.point.Joined (stairFee u v P Q) := (Reading.joined_add hp hq hu hv).symm
  rw [j.map_add, ← s.point_fee hu hv]
  exact land T (s.pre_fee hu hv) ht

end Stair
end OAI.NumberTheory.Langlands
