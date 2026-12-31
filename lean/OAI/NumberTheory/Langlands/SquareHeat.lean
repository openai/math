module

import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Langlands.ReplicationAmbient
public import OAI.ArithmeticGeometry.Langlands.BareProduct
import OAI.ArithmeticGeometry.Langlands.BareProduct.BareScore
public import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-!
# Register heat anchors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

open ArithmeticIntersections.Packet Mark

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]

namespace RankHom

variable (f : RankHom L M)

def mapCentered (x : Centered L) : Centered M :=
  ⟨f.mapScore2 x.val, by simp⟩

@[simp] theorem val_mapCentered (x : Centered L) :
    (f.mapCentered x).val = f.mapScore2 x.val := rfl

@[simp] theorem mapCentered_zero : f.mapCentered 0 = 0 :=
  Centered.val_injective (Score2.toScore_injective f.mapScore_zero)

@[simp] theorem mapCentered_add (x y : Centered L) :
    f.mapCentered (x + y) = f.mapCentered x + f.mapCentered y :=
  Centered.val_injective (Score2.toScore_injective (f.mapScore_add ..))

theorem dist_mapCentered (x y : Centered L) :
    dist (f.mapCentered x) (f.mapCentered y) = Real.sqrt f.scale * dist x y :=
  f.dist_mapScore2 ..

theorem isometry_mapCentered (h : f.scale = 1) : Isometry f.mapCentered :=
  Isometry.of_dist_eq fun x y => by rw [dist_mapCentered, h, Real.sqrt_one, one_mul]

theorem mapCentered_smul {G : Type*} [Group G] [ActsOnScores G]
    [MulAction G L] [MulAction G M] [RankAction G L] [RankAction G M]
    (g : G) (hg : ∀ x, f (g • x) = g • f x) (x) :
    f.mapCentered (g • x) = g • f.mapCentered x := by
  ext
  exact hg _

end RankHom

namespace BlochKato

section
omit [CutOK L] in
variable (L) in
/-- Centered-score heat anchors on finite marker registers. -/
structure Heat where
  line : Set Wire → ℝ → Centered L
end

namespace Heat

open ArithmeticGeometry.Langlands

variable (H : Heat L)

def ambient : Ambient (Centered L) where
  tensor := (· + ·)
  line := H.line

def map (f : RankHom L M) : Heat M where
  line s a := f.mapCentered (H.line s a)

variable [MulAction Sym L] [RankAction Sym L] [MulAction Circuit L] [RankAction Circuit L]

structure Law : Prop where
  line_on {s} (a : ℝ) : IsReg s → On s (H.line s a)
  line_zero {s} : IsReg s → H.line s 0 = 0
  dist_line {s} (a b : ℝ) : IsReg s →
    dist (H.line s a) (H.line s b) = |a - b| * dist (H.line s 1) 0
  line_tensor {s t} (a : ℝ) : IsReg s → IsReg t → Disjoint s t →
    H.line (s ∪ t) a = H.line s a + H.line t a
  control {s t} (c : Circuit) {a b : ℝ} :
    IsReg s → IsReg t → Disjoint s t →
    Moves (s ∪ t) c → (∀ q, Agree s (c q) q) → b ≤ a →
    c • (H.line s a + H.line t b) = H.line s a + H.line t b

variable {H}

theorem Law.ambient (h : H.Law) (P : BareProduct L) : H.ambient.Law where
  zero_sym g := Centered.smul_zero g
  zero_circuit g := Centered.smul_zero g
  dist_sym g := Centered.dist_smul g
  dist_circuit g := Centered.dist_smul g
  tensor_on := by
    rintro s t x y ⟨hs,xs,xc⟩ ⟨ht,ys,yc⟩ -
    refine ⟨⟨hs.finite.union ht.finite, ?_⟩, ?_, ?_⟩
    · exact fun w hw => hw.elim (hs.marker _) (ht.marker _)
    · exact ((xs.mono Set.subset_union_left).prod (ys.mono Set.subset_union_right)).map
        (fun p => p.1+p.2) fun _ => (Centered.smul_add ..).symm
    · intro c hc
      change c • (x+y) = x+y
      rw [Centered.smul_add, xc c (hc.mono (Set.compl_subset_compl.mpr Set.subset_union_left)),
        yc c (hc.mono (Set.compl_subset_compl.mpr Set.subset_union_right))]
  tensor_zero _ := add_zero _
  tensor_comm _ _ _ := add_comm ..
  tensor_assoc hx hy hz d e _ :=
    P.centered_assoc ⟨_,_,Local.of_finite hx.1.finite,Local.of_finite
      (hy.1.finite.union hz.1.finite),hx.2.1,(hy.2.1.mono Set.subset_union_left).prod
      (hz.2.1.mono Set.subset_union_right),d.union_right e⟩
  tensor_circuit {s t x y} c _ hy d hc := by
    change c • (x+y) = c • x + y
    rw [Centered.smul_add, hy.2.2 c (hc.mono (Set.subset_compl_iff_disjoint_right.mpr d))]
  dist_tensor hx hx' hy hy' d :=
    P.centered_dist_sq ⟨_,_,Local.of_finite hx.1.finite,Local.of_finite hy.1.finite,
      hx.2.1.prod hx'.2.1,hy.2.1.prod hy'.2.1,d⟩
  line_on := h.line_on
  line_zero := h.line_zero
  dist_line := h.dist_line
  line_tensor := h.line_tensor
  control := h.control

variable [MulAction Sym M] [RankAction Sym M] [MulAction Circuit M] [RankAction Circuit M]

theorem Law.map (h : H.Law) (f : RankHom L M)
    (hs : ∀ (g : Sym) x, f (g • x) = g • f x)
    (hc : ∀ (c : Circuit) x, f (c • x) = c • f x) :
    (H.map f).Law where
  line_on a r := ⟨r,(h.line_on a r).2.1.map f.mapCentered
    (fun g => f.mapCentered_smul g (hs g) _), by
      intro c m
      change c • f.mapCentered _ = f.mapCentered _
      rw [← f.mapCentered_smul c (hc c), (h.line_on a r).2.2 c m]⟩
  line_zero r := by simp [Heat.map, h.line_zero r]
  dist_line a b r := by
    simp only [Heat.map]
    conv_rhs => arg 2; rw [← f.mapCentered_zero]
    rw [f.dist_mapCentered, f.dist_mapCentered, h.dist_line _ _ r, mul_left_comm]
  line_tensor a r t d := by simp [Heat.map, h.line_tensor a r t d]
  control c _ _ r t d m e l := by
    simp only [Heat.map]
    rw [← f.mapCentered_add, ← f.mapCentered_smul c (hc c), h.control c r t d m e l]

end Heat
end BlochKato

variable [MulAction Sym L] [RankAction Sym L] [MulAction Circuit L] [RankAction Circuit L]

instance [Compatible L] : Compatible (Score L) where
  conj g c d h _ := by ext; exact Compatible.conj g c d h _
  rename s hs hm g hg c h _ := by ext; exact Compatible.rename s hs hm g hg c h _

instance [Compatible L] : Compatible (Score2 L) where
  conj g c d h _ := by ext; exact Compatible.conj g c d h _
  rename s hs hm g hg c h _ := by ext; exact Compatible.rename s hs hm g hg c h _

instance [Compatible L] : Compatible (Centered L) where
  conj g c d h _ := by ext; exact Compatible.conj g c d h _
  rename s hs hm g hg c h _ := by ext; exact Compatible.rename s hs hm g hg c h _

namespace Mark.Nominal

theorem score (h : Nominal L) : Nominal (Score L) := by
  intro x
  choose s hs hh using fun t : ℝ => h (x.ge t)
  refine ⟨⋃ t, s t, Local.iUnion Cardinal.mk_real.le hs, ?_, ?_⟩
  · intro g hg; ext t
    exact ((hh t).1.mono (Set.subset_iUnion s _)) g hg
  · intro c hc; ext t
    exact (hh t).2 c (hc.mono (Set.compl_subset_compl.mpr (Set.subset_iUnion s _)))

theorem score2 (h : Nominal L) : Nominal (Score2 L) := by
  intro x
  obtain ⟨s,hs,a,b⟩ := h.score x.toScore
  exact ⟨s,hs,fun g hg => Score2.toScore_injective (a g hg),
    fun c hc => Score2.toScore_injective (b c hc)⟩

theorem centered (h : Nominal L) : Nominal (Centered L) := by
  intro x
  obtain ⟨s,hs,a,b⟩ := h.score2 x.val
  exact ⟨s,hs,fun g hg => Centered.val_injective (a g hg),
    fun c hc => Centered.val_injective (b c hc)⟩

end Mark.Nominal

end OAI.NumberTheory.Langlands
