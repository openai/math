module
-- OAI.NumberTheory.EllipticRank: sparse.

public import OAI.NumberTheory.RankCircuits.Polygon.Path

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA
open Arena.Pt
variable {g : Scale} {A : Arena g} {V : A.Obj}

theorem discount {f : ℕˢ → g.R} (hf : Legal f)
    {n : ℕˢ} (hn : g.Mod n) {c : g.R} (hc : 0 ≤ c) (h1 : c < 1)
    (z : f 0 ≤ 0)
    (h : ∀ i < n, f (i+1) ≤ c * f i) : f n ≤ 0 := by
  obtain ⟨i,hi,m⟩ := Polygon.max_exists hf hn
  suffices f i ≤ 0 from (m n le_rfl).trans this
  by_cases iz : i = 0
  · rwa [iz]
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := by standardize with iz; exact ⟨i-1,by omega⟩
  have lj : j < n := by standardize with hi; omega
  cash only [m j lj.le, h j lj, hc,h1]

theorem attenuation_bound {f : ℕˢ → g.R} (hf : Legal f)
    {n : ℕˢ} (hn : g.Mod n) (r : ℝˢ) (pr : 0 ≤ r) (ur : r ≤ 1) (h1 : g.res r < 1)
    (h : ∀ i < n, f (i+1) ≤ g.res r * f i) :
    f n ≤ g.res (r ^ n) * f 0 := by
  have mod (i : ℕˢ) : g.Mod (r ^ i) := by
    have : 0 ≤ r^i ∧ r^i ≤ 1 := by
      standardize with pr ur
      exact ⟨pow_nonneg pr _, pow_le_one₀ pr ur⟩
    trop

  apply sub_nonpos.mp
  change f n - g.res' _ (mod n) * f 0 ≤ 0
  refine discount (f := fun i => f i - g.res' _ (mod i) * f 0)
    (by legal) hn (by rtrop) h1 ?_ ?_
  · unfold Scale.res'
    rw [show r ^ (0:ℕˢ) = 1 by standardize; simp, Scale.res_one]
    cash
  · intro i hi
    unfold Scale.res'
    rw [show r ^ (i+1) = r^i*r by standardize; exact pow_succ .., Scale.res_mul (mod i) (by trop)]
    cash only [h i hi]

section
variable (X R : V.Pt) {b : g.R} (p : 0 ≤ b) (q : 2*b ≤ 1)
include p q

private theorem extend_mid :
    X.seg R b = X.seg (X.seg R (2*b)) (1/2) := by
  flat X R
  rw [max_eq_left p, min_eq_left (by cash : b ≤ 1),
    max_eq_left (by cash : 0 ≤ 2*b), min_eq_left q]
  norm_num
  ring

private theorem extend_cost :
    ((X.seg R b).seg R b).d (X.seg R (2*b)) = b * X.d (X.seg R b) := by
  have e : (X.seg R b).seg R b = X.seg R (2*b-b^2) := by
    flat X R
    rw [max_eq_left p, min_eq_left (by cash : b ≤ 1),
      max_eq_left (by cash : 0 ≤ 2*b-b^2), min_eq_left (by cash : 2*b-b^2 ≤ 1)]
    ring
  rw [e,d_seg_same _ _ (by cash) (by cash) (by cash) (by cash),
    X.d_comm (X.seg R b), d_seg_start _ _ p (by cash)]
  rw [abs_of_nonpos (by cash)]; ring

end

private theorem sq_perturb (X Y Y' : V.Pt)
    {h e : g.R} (r : X.d Y ≤ h) (s : Y.d Y' ≤ e) :
    X.d Y ^ 2 ≤ X.d Y' ^ 2 + 2*h*e := by
  cash [X.d_triangle Y' Y, Y.d_comm Y', X.d Y - X.d Y']

/-- Two successive geodesic nudges of size b towards targets
also moving slowly have small squared midpoint defect. -/
theorem two_step (X Y Z R S : V.Pt)
    {b h : g.R} (p : 0 ≤ b) (q : 2*b ≤ 1)
    (xy : X.d Y ≤ h) (zy : Z.d Y ≤ h)
    (rs : S.d R ≤ h)
    (hy : Y.d (X.seg R b) ≤ b^2*h)
    (hz : Z.d (Y.seg S b) ≤ b^2*h) :
    Polygon.defect Z Y X ≤ (4*b*h)^2 := by
  have j := X.d_triangle Y (X.seg R b)
  have hseg := d_seg_diag Y S (X.seg R b) R p (by cash : b ≤ 1)
  have bound : Z.d (X.seg R (2*b)) ≤ 4*b*h := by
    have e₁ := Z.d_triangle (Y.seg S b) ((X.seg R b).seg R b)
    have e₂ := Z.d_triangle ((X.seg R b).seg R b) (X.seg R (2*b))
    rw [extend_cost X R p q] at e₂
    cash
  have d := Polygon.of_mid (Z:=Z) _ (extend_mid X R p q)
  rw [d_comm _ Z] at d
  have b2 := pow_le_pow_left₀ (d_nonneg ..) bound 2
  have l := sq_perturb _ _ _ xy hy
  have r := sq_perturb _ _ _ zy hy

  unfold Polygon.defect at d ⊢
  rw [Y.d_comm X, Z.d_comm X]
  rw [d_comm (X.seg R b) Z] at d
  cash only [d,b2,l,r]

end OAI.NumberTheory.RankCircuits.Ramp
