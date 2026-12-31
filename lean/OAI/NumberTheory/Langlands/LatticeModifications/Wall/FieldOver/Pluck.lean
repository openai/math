module

public import OAI.AlgebraicGeometry.Langlands.Berk.CurvesAPI.CurveAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
import OAI.AlgebraicGeometry.Langlands.FrameSlope

/-!
# Propagation to a prescribed leg in a small CFF star
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.FieldOver

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands

open CFF Berk
open scoped Berk

variable {G : Ground} (F : FieldOver G)
    {L : Type} [Field L] [Algebra G.k L] [Curve G.k L]
    {S : Finset (Place G.k L)}

lemma curves [CurvesAPI] : Curves F.K ∧ Frames G.k F.K :=
  CurvesAPI.both ⟨fun _ h => F.norm_constant h,F.approx⟩
    (G.periodic : LocalFinite G.p G.k)

def atPlace (w : Place G.k L) : Branch F.K G.k L where
  w := w
  ρ := (Algebra.ofId _ _).comp w.residue
  le_one _ := F.norm_constant_le _
  param := by
    have e : w.residue w.param = 0 := (w.residue_zero _).mpr (by simpa using w.has_ord w.param)
    simp [e]

private lemma tiny {b : ℝ} (hb : 0 < b) :
    ∃ r : ℝ, r < b ∧ 0 < r ∧ ∃ z : F.K, ‖z‖ = Real.exp (-r) := by
  have h : (1:ℝ) < G.p := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
  have hp := Real.log_pos h
  obtain ⟨q,hq,hh⟩ := exists_rat_btwn (div_pos hb hp)
  refine ⟨_,(lt_div_iff₀ hp).mp hh,mul_pos hq hp,F.scale q,?_⟩
  rw [norm_scale,pRad,Real.rpow_def_of_pos (by linarith : (0:ℝ) < G.p),mul_comm,neg_mul]

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A]

def Plucks (g : Frame F.K S A) (z : A →ₐ[F.K] F.K) : Prop :=
  IsCurve A ∧
  ∀ (u : (A →ₐ[F.K] F.K) → ℝ),
    WPSHOn {x : Berk A | Covered F.K x} u → (∃ b, ∀ x, u x ≤ b) →
    ∀ w ∈ S, ∀ a, a < u z → ∃ y, (g.branch y).w = w ∧ a < u y

lemma plucks [Curves F.K] (g : Frame F.K S A)
    {r : ℝ} (hr : 0 < r) (hg : g.Full (fun _ => r))
    {z} (hz : (g.branch z).w ∉ S) : F.Plucks g z := by
  classical
  refine ⟨hg.curve,?_⟩
  rintro u hu ⟨b,hb⟩ w hw a ha
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between ha
  obtain ⟨R,hr₁,hr₂,hR⟩ := F.tiny hr
  let m := (b-c)/R
  let s := fun t => m - if t = w then S.card*m else 0
  have hs : ∑ t ∈ S, s t ≤ 0 := by simp [s, Finset.sum_sub_distrib,hw]
  obtain ⟨d,h₁,h₂,hd⟩ := F.tiny (lt_min hr (div_pos (sub_pos.mpr hc)
    (show 0 < |s w| + 1 by positivity)))
  rw [lt_min_iff,lt_div_iff₀ (by positivity)] at h₁
  let p := fun t => if t = w then d else R
  have hp : Strict F.K S p := by
    intro t _
    dsimp [p]
    split
    · exact ⟨h₂,hd⟩
    · exact ⟨hr₂,hR⟩

  have hu' : WPSHOn (g.star p) u := by
    intro x hx
    apply hu
    apply hg.curve.covered
    apply hg.inside
    intro t ht
    exact (hx t ht).trans_lt (by dsimp [p]; split; exact h₁.1; exact hr₁)
  have edge (y) (hy : pt y ∈ g.edge p) : u y ≤ c + g.slope s (pt y) := by
    rw [g.pt_mem_edge hp] at hy
    rw [g.slope_pt, ite_eq_left hy.1, hy.2]
    by_cases e : (g.branch y).w = w
    · rw [e, show p w = d from ite_eq_left rfl]
      exact (h y e).trans (by
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (s w)) h₂.le])
    · apply (hb y).trans
      simp [s,m,p,e,div_mul_cancel₀ _ hr₂.ne']
  have le := g.compare_slope hp G.p G.periodic hs hu' edge z
    ((g.pt_mem_star hp z).mpr ⟨fun h => (hz h).elim,fun h => (hz h).elim⟩)
  rw [g.slope_pt,ite_eq_right hz, add_zero] at le
  exact hc'.not_ge le

end

theorem pluck [CurvesAPI] {b : ℝ} (hb : 0 < b) (hS : S.Nonempty)
    (v : Branch F.K G.k L) (hv : v.w ∉ S) :
    ∃ (A : AffinoidAlg F.K) (g : Frame F.K S A) (z : A →ₐ[F.K] F.K),
      g.branch z = v ∧ (∀ w ∈ S, ∀ x, g.leg w x ≤ b) ∧ F.Plucks g z := by
  obtain ⟨_,_⟩ := F.curves
  obtain ⟨r,h,hp,hr⟩ := F.tiny hb
  obtain ⟨A,g,hg⟩ := Frames.exists_full hS
    (show Strict F.K S (fun _ => r) from fun _ _ => ⟨hp,hr⟩)
  obtain ⟨z,hz⟩ := hg.lift v ⟨fun h => (hv h).elim,fun h => (hv h).elim⟩
  exact ⟨_,g,z,hz,fun _ hw x => by
    have hx : x ∈ g.star (fun _ => r) := by rw [hg.star]; trivial
    exact (hx _ hw).trans h.le, F.plucks g hp hg (by rw [hz]; exact hv)⟩
