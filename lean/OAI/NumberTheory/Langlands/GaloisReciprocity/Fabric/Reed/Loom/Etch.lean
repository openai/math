module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.SpatterOcc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Tumble
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.FibreMoment

/-!
# Reading occupation on a motif
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open MeasureTheory.Langlands

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory TimeGroup

abbrev pen := L.r .low

abbrev Mot (T : Tower B) (b : MountOp S B.R) (i : Alphabet) :=
  Motif T (b.spark i)

structure Etch (D : Profile T.K) (x : L.Cut X i) (m : Mot T b i) : Prop where
  permitted : Permitted c.q (board c) m
  facet : L.pen.pan m = L.facet .low x
  native : Native c.q D
  covers : inflate c.q X.thick ≤ D
  extent : m.extent ≤ D

variable {D : Profile T.K} {x : L.Cut X i} {m : Mot T b i}

private theorem trace_colen (hm : m.extent ≤ D) :
    AddsTo (kappa T.K) (fun z => D z - rk (L.pen.sight z (D z) m))
      (L.pen.pan m).colen := by
  rw [DL.rank (r := L.pen) hm,mass_spark,mul_one]
  exact (AddsTo.of_integrable D.integrable).sub
    (.of_integrable (DL.integrable hm))

variable {L}

namespace Etch

variable (h : L.Etch D x m)
include h

theorem le :
    ∀ᵐ z ∂kappa T.K,
      (L.pen.diag z (D z)).mark (X.thick (map c.q.proj z)) _ ≤ L.pen.sight z (D z) m := by
  have g := (L.pen.sight_le_ae (s := .red (inflate c.q X.thick) ⊥) h.covers h.extent).mp
  rw [pan_red,red_bot,h.facet] at g
  filter_upwards [g (L.fits .low x).le] with z k
  rwa [sight_mark] at k

private theorem patch_eq (E : Set c.sky.Z) (he : MeasurableSet E) :
    ∫ z in map c.q.proj ⁻¹' E, D z - rk (L.pen.sight z (D z) m) ∂(kappa T.K)
      = ∫ z in E, L.base.occ x z ∂c.sky.κ := by
  have cm : Continuous (map c.q.proj) := (map c.q.proj).continuous
  let p := inflate c.q (X.thick.restrict he)
  let n := m.join (.red p ⊥)
  have hn : n.extent ≤ D := by
    refine sup_le h.extent (le_trans (show p ≤ _ from ?_) h.covers)
    rw [inflate_le]
    intro z
    by_cases hz : z ∈ E <;> simp [hz]
  have r : L.pen.pan n = L.facet .low ((L.base.res (mask_patch X he)).cut x) := by
    rw [pan_join,pan_red,red_bot,h.facet]
    exact (L.facet_crop .low (mask_patch X he).starts x).symm
  have e := (L.trace_colen hn).eq
  rw [r] at e
  rw [L.integral_patch x he, ← colen_rk]
  refine Eq.trans ?_ e
  rw [← integral_indicator (cm.measurable he)]
  refine integral_congr_ae ?_
  filter_upwards [h.le] with z hz
  change _ = D z - rk (L.pen.sight _ _ (m.join _))
  rw [sight_join,sight_mark]
  change _ = D z - rk (_ ⊔ (L.pen.diag z (D z)).mark ((X.thick.restrict he) (map c.q.proj z)) _)
  by_cases a : map c.q.proj z ∈ E
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr a),Profile.coe_restrict,
      Set.indicator_of_mem a,sup_eq_left.mpr hz]
  · rw [Set.indicator_of_notMem (mt Set.mem_preimage.mp a), Profile.coe_restrict,
      Set.indicator_of_notMem a, mark_zero,sup_top_eq,diag_rk_top,mass_spark,
      max_eq_left (D.nonneg_apply _),mul_one,sub_self]

theorem occ :
    ∀ᵐ z ∂kappa T.K,
      L.base.occ x (map c.q.proj z) = D z - rk (L.pen.sight z (D z) m) := by
  have cm : Continuous (map c.q.proj) := (map c.q.proj).continuous
  change (inflate c.q (L.base.occ x)).toFun =ᵐ[kappa T.K] (fun z => D z - rk (L.pen.sight z (D z) m))
  refine fibre_moment cm (inflate c.q (L.base.occ x)).integrable
    (L.trace_colen h.extent).integrable ?_ ?_
  · intro u v e
    have d : D u = D v := by
      obtain ⟨q,hq⟩ := h.native
      rw [← hq]
      exact congrArg q e
    rw [d,L.pen.sight_fibre h.permitted e]
    exact congrArg (fun z => L.base.occ x z - _) e
  · intro E he
    rw [h.patch_eq E he,← Profile.mass_restrict (L.base.occ x) he,
      ← mass_inflate c.q ((L.base.occ x).restrict he),
      ← Profile.mass_restrict _ (cm.measurable he)]
    congr 1

end Etch

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
