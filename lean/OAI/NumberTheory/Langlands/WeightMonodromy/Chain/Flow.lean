module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stage

/-!
# Multi-input energy supply

The stage-pad profile on a product is supplied from input profiles,
provided any one input gets the enhancement (the telescoping
product-difference argument).

For polynomial inputs we will also use profiles with guard surcharges.
These collectively supply all output guard barriers, hence with the help
of the seam pad all bonus coupons almost surely except in a thin wedge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

namespace Job

variable (J : Job)

/-- Index the factors of the target monomial. -/
abbrev Factor := Option (Fin J.m)

def factor (i : J.Factor) := i.elim J.left (fun _ => J.right)

lemma factor_leaf (i) : J.Leaf (J.factor i) := by
  cases i
  · exact J.leaf_left
  · exact J.leaf_right

lemma factor_sum (f : Spot → ℝ)
    (h : ∀ j, f (J.node (j+1)) = f (J.node j) + f J.right) :
    ∑ k, f (J.factor k) = f J.last := by
  have e (j : ℕ) : f (J.node j) = f J.left + j * f J.right := by
    induction j with
    | zero => simp [left]
    | succ j ih => rw [h,ih,Nat.cast_add,Nat.cast_one]; ring
  rw [← J.node_last,e,Fintype.sum_option]
  simp [factor]

lemma sum_q : ∑ k, (J.factor k).q = J.last.q :=
  J.factor_sum Spot.q (fun j => (J.node_adds j).radial)

lemma sum_qc : ∑ k, (J.factor k).q * (J.factor k).c = J.last.q * J.last.c :=
  J.factor_sum (fun s => s.q*s.c) (fun j => (J.node_adds j).angular)


open scoped Classical

/-- Request bonus at a single factor. -/
def extra (k i : J.Factor) := if i = k then J.T else 0

lemma extra_sum (k) : ∑ i, J.extra k i = J.T := by simp [extra]
lemma extra_nonneg (k i) : 0 ≤ J.extra k i := by
  unfold extra; split
  · exact J.Tpos.le
  · exact le_rfl

end Job

lemma D_sum {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    D (∑ k, z k) ≤ ∑ k, D (z k) := by
  obtain ⟨f,h⟩ := exists_proj_eq_D (∑ k, z k)
  rw [← h,proj,inner_sum]
  exact Finset.sum_le_sum (fun k _ => proj_le_D ..)

namespace Stencil

variable {J : Job} (P : Stencil J)

lemma line_sum (i : P.points) (x : J.Factor → ℝ) :
    P.line J.last i (∑ k, x k) = ∑ k, P.line (J.factor k) i (x k) := by
  simp only [line,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,J.sum_q]

private lemma agg {ι : Type*} [Fintype ι] {t f : ι → ℝ}
    (h : ∀ i, |t i| ≤ f i) : |∑ i, t i| ≤ ∑ i, f i :=
  (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))

lemma guard_sum (g i) (x w z : J.Factor → ℝ) :
    P.guard g J.last i (∑ k, x k) (∑ k, w k) (∑ k, z k) ≤
      ∑ k, P.guard g (J.factor k) i (x k) (w k) (z k) := by
  have h (k) := (P.guard_le ..).mp
    (le_refl (P.guard g (J.factor k) i (x k) (w k) (z k)))
  rw [P.guard_le]
  simp only [sub_le_iff_le_add] at h ⊢
  have a := agg (fun k => (h k).1.2)
  have b := agg (fun k => (h k).2.1)
  have c := agg (fun k => (h k).2.2)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul,J.sum_q,J.sum_qc] at a b c
  exact ⟨⟨Finset.sum_nonneg (fun k _ => (h k).1.1),a⟩,b,c⟩

lemma bar_sum (g i) (x w z : J.Factor → ℝ) :
    P.bar g P.M J.last i (∑ k, x k) (∑ k, w k) (∑ k, z k) ≤
      ∑ k, P.bar g P.M (J.factor k) i (x k) (w k) (z k) := by
  simp only [bar, Finset.sum_add_distrib, ← Finset.mul_sum,P.line_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.guard_sum ..) P.Mpos.le)

variable {P}

/-- Product supply with one enhancement, in the plane. -/
lemma Stage.supply_sky (S : Stage P) (l) (z : J.Factor → ℂ) :
    S.sky (∑ k, z k) ≤ ∑ k, S.sea (J.factor k) (J.extra l k) (z k) := by
  let Z := ∑ k, z k
  let cost := ∑ k, S.sea (J.factor k) (J.extra l k) (z k)
  have rad : D Z ≤ ∑ k, D (z k) := D_sum z
  have base : S.t * ∑ k, D (z k) ≤ cost := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => S.sea_ge ..)
  have simple := mul_le_mul_of_nonneg_left rad S.tpos.le
  change S.sky Z ≤ cost
  rcases le_or_gt (P.stagePad Z) 0 with hz|hz
  · rw [sky,skyEx,S.base_apply]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos S.apos.le hz)).trans
      (simple.trans base)

  by_cases small : (∑ k, D (z k)) ≤ 2*J.Q
  · obtain ⟨i,hi⟩ := P.pad_line hz
    have input (k) : D (z k) ≤ 2*J.Q :=
      (Finset.single_le_sum (f := fun k => D (z k)) (fun _ _ => D_nonneg _) (Finset.mem_univ k)).trans small
    have line : P.line J.last i (D Z) ≤ P.line J.last i (∑ k, D (z k)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub
        (mul_le_mul_of_nonneg_left rad (by norm_num)) le_rfl)
        (mul_nonneg P.Lpos.le (P.pos i).le)
    rw [sky,skyEx,S.base_apply]
    apply le_trans _ (Finset.sum_le_sum (fun k _ =>
      S.sea_small (J.factor_leaf k).toFit (J.extra l k) (z k) (input k) i))
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,J.extra_sum]
    rw [P.line_sum] at line
    exact add_le_add simple (mul_le_mul_of_nonneg_left
      (hi.trans (add_le_add line le_rfl)) S.apos.le)
  · apply (S.sky_top Z).trans
    rw [S.base_apply]
    have money : D Z + 1 ≤ ∑ k, D (z k) := by
      linarith only [small,J.Q_ge,(P.pad_radius hz).2.2.1]
    exact (by
      linarith only [mul_le_mul_of_nonneg_left money S.tpos.le, base,S.high])

namespace Rig

def plane : Space →ₗ[ℝ] ℂ := (WithLp.sndL ..).toLinearMap

variable (g : Rig P)

/-- Up slant. -/
def h (z : Space) : ℝ := g.σ * z.fst

/-- Normalized axial momentum. -/
def u (z : Space) := g.h z / g.scale

def hMap : Space →ₗ[ℝ] ℝ := g.σ • (WithLp.fstL ..).toLinearMap

def uMap : Space →ₗ[ℝ] ℝ where
  toFun := g.u
  map_add' _ _ := by unfold u h; simp; ring
  map_smul' _ _ := by unfold u h; simp; ring

lemma convex_h : IsAffSup g.h := .linear g.hMap

def guards (s : Spot) (z : Space) :=
  P.env fun i => P.bar J.γ P.M s i (J.x z.snd) (J.w z.snd) (g.u z)

def common (z : Space) := (g.h z)⁺ + g.t * D z.snd

/-- Barrier profile. -/
def shield (s : Spot) (z : Space) := g.common z + g.a * g.guards s z

def ambient (s : Spot) (z : Space) :=
  (g.h z)⁺ + (g.body s z.snd + g.a * P.G s 0 (D z.snd))

/-- Poly slot heating profile, for input slots. -/
def poly (s : Spot) (z : Space) :=
  max (g.shield s z) (g.ambient s z)

/-- Reserve from poly heating profile, for output monomial. -/
def reserve := g.shield J.last

lemma convex_hp : IsAffSup (fun z => (g.h z)⁺) := g.convex_h.max (.const _)

lemma convex_guards (s) : IsAffSup (g.guards s) :=
  P.convex_env (fun i => P.convex_bar (J.longitudinal.comp plane)
    (J.lateral.comp plane) g.uMap J.γ s i)

lemma convex_shield (s) : IsAffSup (g.shield s) :=
  (g.convex_hp.add ((convexD.comp_linear plane).const_mul g.tpos.le)).add
    ((g.convex_guards s).const_mul g.apos.le)

lemma convex_poly {s} (hs : J.Fit s) : IsAffSup (g.poly s) :=
  (g.convex_shield s).max (g.convex_hp.add
    (((convexBody (g.body s)).comp_linear plane).add
      (((P.convex_radial hs 0).comp_linear plane).const_mul g.apos.le)))


lemma le_guards (s i z) :
    P.bar J.γ P.M s i (J.x z.snd) (J.w z.snd) (g.u z) ≤ g.guards s z :=
  P.le_env (fun i => P.bar J.γ P.M s i (J.x z.snd) (J.w z.snd) (g.u z)) i

lemma shield0 {s} (hs : J.Fit s) : g.shield s 0 = 0 := by
  have a : g.guards s 0 = 0 := by
    apply le_antisymm _ (P.env_nn _)
    apply P.env_le le_rfl
    intro i
    exact le_of_add_le_of_nonneg_left
      (P.bar_low (x := J.x 0) (w := J.w 0) (z := g.u 0) hs J.γ_pos.le le_rfl i
        (by simpa [Job.x,proj] using J.bottom_pos.le)
        (by simpa [Job.w,proj] using J.bottom_pos.le)
        (by simpa [u,h] using J.bottom_pos.le)).le J.Epos.le
  simp [shield,common,h,a]

lemma poly0 {s} (hs : J.Fit s) : g.poly s 0 = 0 := by
  have d := P.G_bottom hs J.Hpos.le (x := 0) (by simpa using J.bottom_pos.le)
  simp [poly,g.shield0 hs,ambient,h,d]

lemma common_sum (z : J.Factor → Space) : g.common (∑ k, z k) ≤ ∑ k, g.common (z k) := by
  unfold common
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · apply max_le _ (Finset.sum_nonneg (fun _ _ => posPart_nonneg _))
    change g.hMap (∑ k, z k) ≤ _
    rw [map_sum]
    exact Finset.sum_le_sum (fun _ _ => le_max_left ..)
  · apply mul_le_mul_of_nonneg_left _ g.tpos.le
    change D (plane (∑ k, z k)) ≤ _
    rw [map_sum]
    exact D_sum _

lemma supply_reserve (z : J.Factor → Space) :
    g.reserve (∑ k, z k) ≤ ∑ k, g.poly (J.factor k) (z k) := by
  have c (k) : g.shield (J.factor k) (z k) ≤ g.poly (J.factor k) (z k) := le_max_left ..
  apply le_trans _ (Finset.sum_le_sum (fun k _ => c k))
  unfold reserve shield
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add (g.common_sum z)
  apply mul_le_mul_of_nonneg_left _ g.apos.le
  apply P.env_le (Finset.sum_nonneg (fun _ _ => P.env_nn _))
  intro i
  change P.bar _ _ _ _ ((J.longitudinal.comp plane) _) ((J.lateral.comp plane) _) (g.uMap _) ≤ _
  rw [map_sum,map_sum,map_sum]
  exact (P.bar_sum ..).trans (Finset.sum_le_sum (fun _ _ => g.le_guards ..))

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
