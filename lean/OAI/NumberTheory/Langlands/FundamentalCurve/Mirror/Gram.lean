module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sector
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Canopy
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Target
public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! Scalar Gram and mirror data of a mosaic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {L : Type} [AddCommGroup L] [Phases]

namespace Badge

variable (b : Badge L)

def cross (x y : L) := b.v x ⬝ᵥ b.B *ᵥ b.v y

lemma cross_self (x) : b.cross x x = b.q x := rfl

lemma cross_symm (x y) : b.cross x y = b.cross y x := by
  rw [cross, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, b.symm.eq]; rfl

lemma cross_add (x y z) : b.cross x (y+z) = b.cross x y + b.cross x z := by
  rw [cross, map_add, mulVec_add, dotProduct_add]; rfl

lemma cross_smul (x y) (n : ℤ) : b.cross x (n • y) = n * b.cross x y := by
  rw [cross, map_zsmul, mulVec_smul, dotProduct_smul]; rfl

lemma q_add (x y) : b.q (x+y) = b.q x + b.q y + 2 * b.cross x y := by
  rw [← cross_self, cross_add, cross_symm, cross_add, cross_symm _ (x+y),
    cross_add, cross_symm _ y x, cross_self, cross_self]
  ring

lemma gram_apply (x i j) : b.gram x i j = b.cross (x i) (x j) := by
  rw [gram, Matrix.mul_assoc]; rfl

end Badge


namespace Mosaic

open Filter

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] [LengthComplete C] {X : C}
variable (a : Mosaic L X)

abbrev badge (i) := (a.tile i).badge
abbrev cross (i) := (a.badge i).cross

def off (x y : L) : ℝ := ∑ i, (a.cross i x y : ℝ) * len C (a.piece i)

def euler (x y : L) : ℝ :=
  ∑ i, ((a.q i x : ℝ) * a.q i y - (a.cross i x y : ℝ)^2) * len C (a.piece i)

omit [LengthComplete C] in
lemma euler_scale (x y) (n : ℤ) : a.euler x (n • y) = (n : ℝ)^2 * a.euler x y := by
  simp only [euler, q, cross, Tile.q, Badge.q_smul, Badge.cross_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold badge
  push_cast
  ring

variable [Division] [TorsionData] [UnaryLaws]

def data : MirrorData (Sb X) L := ⟨a.degree, a.euler⟩

abbrev probes (x : L) (n : ℕ) := (a.ribbon ((n:ℤ) • x)).inst

variable [PhaseLaws] [TorsionLaws] [Random.API]

lemma val_top (x) : a.data.val x ⊤ = a.total x := by
  simp [data, MirrorData.val, a.degree_top]

lemma polar (x y) : a.data.Polar x y (a.off x y) := by
  intro r
  simp only [a.val_top, total, off, Tile.q, Badge.q_add, Badge.q_smul,
    Badge.cross_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Badge.cross_symm _ y x]
  unfold cross badge
  push_cast
  ring

lemma bounded (x) : (a.degree x).hn.Bounded := by
  obtain ⟨m, hm⟩ := (Set.finite_range (fun i => a.q i x)).bddBelow
  obtain ⟨n, hn⟩ := (Set.finite_range (fun i => a.q i x)).bddAbove
  use m, n
  rw [Score.InRange, ← Score.ge_eq_top, ← Score.gt_eq_bot]
  constructor
  · apply top_unique
    apply Degree.IsOpt.le_hn_ge
    obtain ⟨B,hB⟩ := (a.degree x).exists_isOpt m
    rw [Degree.isOpt_iff, a.degree_top, EReal.coe_le_coe_iff]
    have := a.floor x m (fun i => by exact_mod_cast hm ⟨i, rfl⟩) B
    rw [hB.degree_eq, EReal.coe_le_coe_iff] at this
    linarith
  · apply bot_unique
    apply Degree.IsOpt.hn_gt_le
    obtain ⟨B,hB⟩ := (a.degree x).exists_isOpt n
    rw [Degree.isOpt_iff]
    have := a.upper x n B (fun i hi => (hi.not_ge (hn ⟨i,rfl⟩)).elim)
    rw [hB.degree_eq, EReal.coe_le_coe_iff] at this
    simpa using this

lemma basic : a.data.Basic where
  bounded := a.bounded
  scale n x hn := by
    have : NeZero (n:ℤ) := ⟨by omega⟩
    ext B
    simpa [data] using a.degree_scale (n:ℤ) x B
  e_scale n x y _ := by simpa [data] using a.euler_scale x y (n:ℤ)

lemma probing (x) : Random.Probes (a.probes x) (a.data.d x) where
  eventually_good := Eventually.of_forall (fun _ => (a.full _).good)
  eventually_degree := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [probes, data, degree, Ribbon.deg] using a.basic.scale n x hn



end Mosaic

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
