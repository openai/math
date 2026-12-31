module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Slot
public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Behavior of slot tolls under block operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open scoped Ac
open Backstage

variable {D : Ac.{0}} [Abel D]
variable {I : Type} [Fintype I]

/-- Inequalities around grading. -/
structure Splits {X : I → D} (d : Sb (bipro X) → ℝ) (g : ∀ i, Sb (X i) → ℝ) : Prop where
  sum_le U : ∑ i, g i (U i) ≤ d (Sb.prodPi U)
  le_grade (o : LinearOrder I) U : d U ≤ ∑ i, g i (U.head o i)

namespace Splits

variable {X : I → D} {d e : Sb (bipro X) → ℝ} {g k : ∀ i, Sb (X i) → ℝ}

lemma prodPi (h : Splits d g) (U) : d (Sb.prodPi U) = ∑ i, g i (U i) :=
  le_antisymm (by
    let o := LinearOrder.lift' _ (Fintype.equivFin I).injective
    simpa using h.le_grade o (Sb.prodPi U)) (h.sum_le _)

lemma top (h : Splits d g) : d ⊤ = ∑ i, g i ⊤ := by simpa using h.prodPi (fun _ => ⊤)

lemma add (h : Splits d g) (j : Splits e k) :
    Splits (fun x => d x + e x) (fun i x => g i x + k i x) :=
  ⟨fun _ => by rw [Finset.sum_add_distrib]; exact add_le_add (h.sum_le _) (j.sum_le _),
    fun _ _ => by rw [Finset.sum_add_distrib]; exact add_le_add (h.le_grade ..) (j.le_grade ..)⟩

lemma sum {J : Type} [Fintype J] {d : J → Sb (bipro X) → ℝ} {g : J → ∀ i, Sb (X i) → ℝ}
    (h : ∀ j, Splits (d j) (g j)) :
    Splits (fun x => ∑ j, d j x) (fun i x => ∑ j, g j i x) where
  sum_le U := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ => (h j).sum_le _
  le_grade o U := by rw [Finset.sum_comm]; exact Finset.sum_le_sum fun j _ => (h j).le_grade ..

end Splits

variable [Tensor D] [Measured D]

/-- Inequality when padding by Y. -/
structure Pads {X Y : D} (d : Sb X → ℝ) (e : Sb (Y ⊗ₒ X) → ℝ) : Prop where
  le U : len D Y * d U ≤ e ((tLeft Y).sub U)
  top : len D Y * d ⊤ = e ⊤

namespace Pads

variable {X Y : D}

lemma add {d g : Sb X → ℝ} {e k : Sb (Y ⊗ₒ X) → ℝ} (h : Pads d e) (j : Pads g k) :
    Pads (fun x => d x + g x) (fun x => e x + k x) where
  le U := by rw [mul_add]; exact add_le_add (h.le U) (j.le U)
  top := by rw [mul_add, h.top, j.top]

lemma sum {d : I → Sb X → ℝ} {e : I → Sb (Y ⊗ₒ X) → ℝ} (h : ∀ i, Pads (d i) (e i)) :
    Pads (fun x => ∑ i, d i x) (fun x => ∑ i, e i x) where
  le U := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => (h i).le U

  top := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (h i).top

end Pads

namespace Stage

open Combinatorics.Langlands

variable [LengthComplete D]
variable {C M : Ac.{0}} [Tensor C] [Abel C] [Abel M] {f : TFun C D} {W : Backstage C M}
variable {X Y : Stage f} {A : W.Lift X.raw} {B : W.Lift Y.raw} {d : M → ℝ} {R : ℝ}

lemma rent_link (p : Permit W f d R) (e : Link X Y) (h : A.Has B e.raw) (x : Sb X.out) :
    Y.rent B d R (e.out.sub x) = X.rent A d R x := by
  obtain ⟨g, (hg : A.Shows B g.hom e.raw.hom)⟩ := h
  unfold rent toll
  rw [← g.sub.surjective.iSup_comp]
  refine iSup_congr fun U => ?_
  rw [offer, offer]
  rw [show g.sub U = g.hom.push U from rfl, p.charge.add.push g.hom_monic,
    project_push p.toStudio hg e.ok]
  have hr : rdist (e.out.sub x) (e.out.hom.push (X.project A U)) = rdist x (X.project A U) :=
    (e.out.rankHom.rdist_apply _ _).trans (one_mul _)
  rw [hr]

lemma rent_pad [TensorExact C] [TensorMeasured D] (p : X.Paid A d R) (Y : Stage f) :
    Pads (Y := Y.out) (X.rent A d R) ((Y.tensor X).rent (A.pad Y.raw) d R) where
  top := by
    rw [p.top, (p.pad Y).top, ← Y.wt_eq]
    exact (p.charge.scale ..).symm
  le x := by
    rw [rent, toll, Real.mul_iSup_of_nonneg ((len D).nonneg _)]
    refine ciSup_le fun U => ?_
    apply le_trans _ ((p.pad Y).sound.offer_le _ ((W.act.left Y.raw).sub U))
    rw [offer, offer]
    rw [project_pad Y X p.toStudio, p.charge.add.image (p.good.act_exact.left Y.raw)]
    have hc : d ((W.act.left Y.raw) U.obj) = len D Y.out * d U.obj := by
      rw [← Y.wt_eq]
      exact p.charge.scale ..
    have hr : rdist ((tLeft Y.out).sub x) ((tLeft Y.out).sub (X.project A U)) =
        len D Y.out * rdist x (X.project A U) :=
      ((tLeft_scales Y.out).rankHom _).rdist_apply ..
    rw [hc, hr]
    exact le_of_eq (by ring)

lemma rent_splits {S : I → Stage f} {L : ∀ i, W.Lift (S i).raw}
    (p : Permit W f d R) (h : ∀ i, (S i).Paid (L i) d R) :
    Splits (X := fun i => (S i).out) ((sum S).rent (Lift.sum L) d R)
      (fun i => (S i).rent (L i) d R) where
  sum_le x := by
    refine sum_ciSup_le fun y => ?_
    apply le_trans _ ((Paid.sum p h).sound.offer_le _ (Sb.prodPi y))
    simp only [offer, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [p.charge.add.sum_prodPi, project_prodPi p.toStudio]
    rw [← Sb.prodPiHom_apply, ← Sb.prodPiHom_apply, RankHom.rdist_apply,
      Sb.scale_prodPiHom, one_mul, rdist_pi]
  le_grade o x := by
    refine ciSup_le fun y => ?_
    apply le_trans _ (Finset.sum_le_sum fun i _ => (h i).sound.offer_le _ (y.head o i))
    simp only [offer, project_head p.toStudio, Finset.sum_sub_distrib,
      p.charge.add.sum_head, ← Finset.mul_sum]
    gcongr
    · exact p.nonneg
    · have hr := (Sb.headMono _ o).rdist_le x ((sum S).project (Lift.sum L) y)
      rw [Sb.scale_headMono, one_mul, rdist_pi] at hr
      exact hr

variable [TensorExact C]

omit [LengthComplete D] in
lemma mirror_permit (hf : f.Exact) (hR : 0 ≤ R) :
    Permit (mirror C) f (fun _ => 0) R :=
  Permit.zero ⟨hf,mirror_good⟩ hR

lemma barrier_link (hf : f.Exact) (hR : 0 ≤ R) (e : Link X Y) (x : Sb X.out) :
    Y.barrier R (e.out.sub x) = X.barrier R x := by
  rw [← rent_selfLift, ← rent_selfLift]
  exact rent_link (mirror_permit hf hR) e (has_mirror ..) _

lemma rent_mirror (hf : f.Exact) (hR : 0 ≤ R) (L : (mirror C).Lift X.raw) :
    X.rent L (fun _ => 0) R = X.barrier R := by
  rw [← rent_selfLift]
  funext x
  have hl := rent_link (mirror_permit hf hR) (.refl X) (has_mirror X.selfLift L _) x
  rw [show (Link.refl X).out.sub x = x from show (aid _).push x = x by simp] at hl
  exact hl

lemma barrier_pad [TensorMeasured D] (hf : f.Exact) (hR : 0 ≤ R) (X Y : Stage f) :
    Pads (Y := Y.out) (X.barrier R) ((Y.tensor X).barrier R) := by
  simpa only [rent_mirror hf hR] using rent_pad (X.paid_selfLift hf hR) Y

lemma barrier_splits (hf : f.Exact) (hR : 0 ≤ R) (S : I → Stage f) :
    Splits (X := fun i => (S i).out) ((sum S).barrier R) (fun i => (S i).barrier R) := by
  simpa only [rent_mirror hf hR] using
    rent_splits (mirror_permit hf hR) (fun i => (S i).paid_selfLift hf hR)

end Stage

namespace Stage

variable [LengthComplete D]
variable {C M : Ac.{0}} [Tensor C] [Abel C] [Abel M] {f : TFun C D} {W : Backstage C M}
variable {R : ℝ} {d : M → ℝ}

/-- With barrier cleared on a spectator cut we also get a lower estimate when
evaluating a new slot's toll at that cut (padded into the enlarged block). -/
lemma rent_lower [TensorExact C] [TensorMeasured D] {X Y : Stage f} {B : W.Lift Y.raw}
    (p : Y.Paid B d R) {T : ℝ} (hT : 1 ≤ T) (x : Sb X.out) (hx : X.barrier T x = 0) :
    rk x * d B.obj ≤
      (X.tensor Y).rent (B.pad X.raw) d R ((tRight Y.out).sub x) := by
  let c := |d B.obj| + R * len D Y.out
  have hc : 0 ≤ c := add_nonneg (abs_nonneg _) (mul_nonneg p.nonneg ((len D).nonneg _))
  rw [← zero_add (rk x * _), ← mul_zero c, ← hx, ← le_sub_iff_add_le]
  rw [barrier, toll, Real.mul_iSup_of_nonneg hc]
  refine ciSup_le fun U => ?_
  rw [le_sub_iff_add_le]
  apply le_trans _ ((p.pad X).sound.offer_le _ ((W.act.right B.obj).sub U))
  rw [offer, zero_sub, offer, project_pad_right _ _ p.toStudio,
    p.charge.add.image (p.good.act_exact.right _)]
  have e : d ((W.act.right B.obj) U.obj) = rk (X.present U) * d B.obj := by
    rw [X.rk_present p.exact]
    exact p.charge.scale ..
  rw [e]

  have hr : rdist ((tRight Y.out).sub x) ((tRight Y.out).sub (X.present U)) =
      len D Y.out * rdist x (X.present U) :=
    ((tRight_scales Y.out).rankHom _).rdist_apply ..
  rw [hr]
  have bd : (rk x - rk (X.present U)) * d B.obj ≤ rdist x (X.present U) * |d B.obj| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_rk_sub_le_rdist ..) (abs_nonneg _)
  have bd' := mul_le_mul_of_nonneg_left hT (mul_nonneg hc (rdist_nonneg x (X.present U)))
  unfold c at bd' ⊢
  linear_combination bd + bd'

end Stage

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
