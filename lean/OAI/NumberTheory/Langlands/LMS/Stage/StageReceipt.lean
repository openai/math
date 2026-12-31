module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
public import OAI.NumberTheory.Langlands.LMS.AtlasPack
public import OAI.NumberTheory.Langlands.Search.Receipt
import OAI.NumberTheory.Langlands.LMS.ArithSetup.Degrees.ArithFlag

/-!
# Stage as target of postage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Search Arrows

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  (S : Stage C n) {A : Row C}

/-- Arithmetic setup (here not intended to satisfy `Good` when stage
degree is not exact). -/
abbrev postSetup : ArithSetup C V where
  G := S.G
  L := S.L
  sun := S.R
  wt := n
  height := S.ht.h
  Neutral _ := True

theorem post_minimizer (r : RefSpec V) (z : S.Refs r A) :
    S.postSetup.minimizer r z = S.minimizer r z := rfl

variable [JTheory.{0}] [HaveHeight.{0,0}]

private theorem post_degrees : S.postSetup.Degrees A where
  cone := S.cone
  good := S.goodHeight A
  height_shift := S.h_shift
  base s z := by
    have eq : (fun x =>
        -baseCost n S.ht.h (fun v => S.sunFamily A (.loc v)) s z x) = S.ht.adj s z :=
      funext (S.neg_baseCost s z)
    exact show Supermodular _ from eq.symm ▸ S.ht.adj_supermod s z

namespace AtlasBridge

open Combinatorics.Langlands Geometry.Langlands

variable {S} {D : Ac.{0}} {v : Rows.View C D} {T : Atlas n D} (b : S.AtlasBridge v T)
variable [RecognitionAPI.{0}] [AtlasTheorem]
variable (g : T.gen.Indicators) (w : ∀ i, (T.loc i).Windows)
variable {X : D} (j : v.Frame X A)


theorem receipt [FlagLayerTheorem.{0}] (hd : A.dim = 1) :
    Receipt S.postSetup ((T.present g w).degree X) (b.asScore g j) where
  neutral := by
    have h := b.flat.present g w
    exact ⟨h.d_nonpos _, h.d_top _⟩
  mass := by
    change (len g.D).sb (⊤ : Sb (g.gen X)) = _
    rw [Length.sb_top, g.len_gen, b.gen.mass j, hd]
  zero := b.asScore_zero g j
  dist_eq x y := by rw [b.dist_asScore, hd, Real.sqrt_one, one_mul]
  surj := (b.asScore g j).surjective
  law x := by rw [b.law_asScore, hd, ENNReal.ofReal_one, one_smul]
  cone := S.cone
  good := S.goodHeight A
  head u x hx := by
    rw [b.degree_eq g j w, FlagLayerTheorem.degree_val, ← hx, b.flagDegree_asScore,
      hd, EReal.coe_one, one_mul]
    exact (neg_neg _).symm
  flag hs z := S.post_degrees.flag _ (b.asScore_zero g j) (b.asScore_shift g j)
    (b.asScore_dilate g j) (b.continuous_asScore_symm g j) hs z

omit [HaveHeight] in
theorem windowReceipt [AtlasPrismTheorem] {i}
    (Q : (T.present g w).Room (T.station g w) i X) (hd : A.dim = 1) :
    WindowReceipt S.postSetup (b.asScore g j) i Q.prism (b.asRoom j Q) where
  dist_eq x y := by
    rw [← BTMetric.dist_eq_d₂, b.dist_asRoom, hd, Real.sqrt_one, one_mul]
  send x := b.send_asScore ..
  J x y := by
    rw [b.j_asScore, hd, one_mul]
    exact (S.J_loc ..).symm

end AtlasBridge
end OAI.NumberTheory.Langlands.LMS.Stage
