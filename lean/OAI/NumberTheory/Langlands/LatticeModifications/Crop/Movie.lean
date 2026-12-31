module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Perform
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Scan
import OAI.NumberTheory.Langlands.BLine.Inf
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Scanning a show
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Real

open Set ArithmeticIntersections.Reel BLine Rates

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}
  {U : Set (BLine Ω)} {X : Ω → Playbill (S A)}
  {g : S A} {d r a m α : ℝ}

/-- Raw cost, scanning against a fixed background. -/
def priceAt (g : S A) (r a m : ℝ) (X : Playbill (S A)) (s : ℝ) :=
  (X.cost r (shift g (-s)) - a) / m

lemma priceAt_continuous (X : Playbill (S A)) : Continuous (priceAt g r a m X) :=
  ((((continuous_gap_shift ..).comp continuous_neg).add continuous_const).sub
    continuous_const).div_const _

private lemma optimal {f : ℝ → ℝ} (hc : Continuous f) (hd : 0 ≤ d) :
    IsGLB ((fun s => f s / α - s) '' Icc (-d) d) (-scanOn (-d) d α f) := by
  have h := isCompact_Icc (a := -d) (b := d) |>.image (continuous_id'.sub (hc.div_const α))
  have w := (isLUB_csSup ((nonempty_Icc.mpr (neg_le_self hd)).image _) h.bddAbove)
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [neg_le,neg_sub]
    exact w.1 ⟨x,hx,rfl⟩
  · intro z hz
    rw [le_neg]
    apply w.2
    rintro _ ⟨x,hx,rfl⟩
    rw [le_neg,Pi.sub_apply,neg_sub]
    exact hz ⟨x,hx,rfl⟩

private lemma uniform_lip (hm : 0 < m) (ha : 0 < α) (X : Playbill (S A)) :
    LipschitzWith (NNReal.mk (1/m/α) (by positivity) + (1 : NNReal))
      (fun s => priceAt g r a m X s / α - s) := by
  apply LipschitzWith.sub _ LipschitzWith.id
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  have h := (lipschitz_gap_shift X.display g).dist_le_mul (-s) (-t)
  rw [dist_neg_neg,NNReal.coe_mk,LMS.mass,one_mul,Real.dist_eq] at h
  rw [Real.dist_eq,priceAt,priceAt,← sub_div,← sub_div,Playbill.cost,Playbill.cost,
    sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,abs_div,abs_div,abs_of_pos hm,
    abs_of_pos ha,NNReal.coe_mk]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hm.le) ha.le).trans ?_
  exact le_of_eq (by ring)

/-- Analytic motion for scans of shows performing on each subdomain. -/
lemma movie [CompleteSpace Ω]
    (hU : IsOpen U) (hd : 0 < d) (hm : 0 < m) (ha : 0 < α)
    (play : ∀ V, IsOpen V → V ⊆ U →
      ∃ T : Theater Ω S, T.U = V ∧ T.Pass ∧ ∀ z, pt z ∈ V →
        ∃ o R, Performs T z R r o X ∧ shift o (-R) ≤ shift g (-d)) :
    WPSHOn U (fun z => -scanOn (-d) d α (priceAt g r a m (X z))) := by
  refine wpshOn_of_inf_Icc (F := fun z s => priceAt g r a m (X z) s / α - s)
    hU (show -d < d by linarith)
    (fun _ _ => (uniform_lip hm ha _).lipschitzOnWith) ?_
    (fun _ _ => optimal (priceAt_continuous ..) hd.le)
  intro V hV hv s hs dom
  obtain ⟨T,rfl,pass,h⟩ := play V hV hv
  have hg : T.Pos (fun z => shift g (-(s z))) :=
    (Jensen.SignedOn.const _).shift hs.neg
  have wh := Performs.wpsh (X := X) (r := r) pass hg (by
    intro z hz
    obtain ⟨o,R,v,f⟩ := h z hz
    exact ⟨_,_,v,f.trans (shift_mono le_rfl (neg_le_neg (dom z hz).2.le))⟩)
  convert! (((wh.add (wpshOn_const (-rk g - a))).add hs.wpshOn).const_mul
    (by positivity : 0 ≤ 1/m/α)).add hs.neg.wpshOn using 1
  ext z
  simp only [priceAt,Playbill.cost,gap_eq,BT.rk_shift,LMS.mass]
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
