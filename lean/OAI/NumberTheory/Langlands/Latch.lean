module

public import OAI.NumberTheory.Langlands.Panel.BoardLink
import OAI.NumberTheory.Langlands.RelA.Conveys
import OAI.NumberTheory.Langlands.RelA.Rank

/-!
# A cut-pair latch

For generic divisibility. Cut x represented by a stable board cut, its twist below y.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {D : Ac} [Abel D] [Measured D]

namespace RelA
variable {X Y : D} (R : RelA X Y)

theorem push_sup_error (a b) :
    dist (R.push (a ⊔ b)) (R.push a ⊔ R.push b) ≤ 3 * R.defect (len D) := by
  let c := R.push a ⊔ R.push b
  have le : c ≤ R.push (a ⊔ b) := sup_le (R.push_mono le_sup_left) (R.push_mono le_sup_right)
  change gap _ c + gap c (R.push (a ⊔ b)) ≤ _
  rw [gap_eq_zero.mpr le, add_zero]
  apply (gap_triangle _ (R.push (R.flip.push c)) _).trans
  have aux x (hx : R.push x ≤ c) : gap x (R.flip.push c) ≤ R.defect (len D) :=
    (gap_anti_right (R.flip.push_mono hx) _).trans
      ((gap_le_rdist ..).trans ((dist_comm ..).le.trans (R.dist_push_push x)))
  have h₁ := gap_sup_add_gap_inf a b (R.flip.push c) (R.flip.push c)
  rw [sup_idem,inf_idem] at h₁
  have h₂ : gap (R.push (R.flip.push c)) c ≤ R.defect (len D) := by
    apply (gap_le_rdist ..).trans
    simpa only [flip_flip,defect_flip] using! R.flip.dist_push_push c
  linarith [aux a le_sup_left, aux b le_sup_right, gap_nonneg (a ⊓ b) (R.flip.push c),
    R.gap_push (a ⊔ b) (R.flip.push c)]

theorem push_inf_error (a b) :
    dist (R.push (a ⊓ b)) (R.push a ⊓ R.push b) ≤ 3 * R.defect (len D) := by
  let c := R.push a ⊓ R.push b
  have le : R.push (a ⊓ b) ≤ c := le_inf (R.push_mono inf_le_left) (R.push_mono inf_le_right)
  change gap _ c + gap c (R.push (a ⊓ b)) ≤ _
  rw [gap_eq_zero.mpr le, zero_add]
  apply (gap_triangle _ (R.push (R.flip.push c)) _).trans
  have aux x (hx : c ≤ R.push x) : gap (R.flip.push c) x ≤ R.defect (len D) :=
    (gap_mono_left (R.flip.push_mono hx) _).trans ((gap_le_rdist ..).trans (R.dist_push_push x))
  have h₁ := gap_sup_add_gap_inf (R.flip.push c) (R.flip.push c) a b
  rw [sup_idem,inf_idem] at h₁
  have h₂ : gap c (R.push (R.flip.push c)) ≤ R.defect (len D) := by
    apply (gap_le_rdist ..).trans
    rw [rdist_comm]
    simpa only [flip_flip,defect_flip] using! R.flip.dist_push_push c
  linarith [aux a inf_le_left, aux b inf_le_right, gap_nonneg (R.flip.push c) (a ⊔ b),
    R.gap_push (R.flip.push c) (a ⊓ b)]

end RelA

namespace Panel
variable {C : Ac} [Abel C] [Measured C]
variable {Ω ι : Type} (P : Panel Ω C D) {X : C} (L : Layout X ι)

theorem stamp_sup_error (a b : P.Board L) :
    dist (P.stamp L (a ⊔ b)) (P.stamp L a ⊔ P.stamp L b) ≤ 3 * L.defect (len C) := by
  apply ((P.J.relMap L.pack).push_sup_error ..).trans
  rw [P.scales_J.defect_eq]; rfl

theorem stamp_inf_error (a b : P.Board L) :
    dist (P.stamp L (a ⊓ b)) (P.stamp L a ⊓ P.stamp L b) ≤ 3 * L.defect (len C) := by
  apply ((P.J.relMap L.pack).push_inf_error ..).trans
  rw [P.scales_J.defect_eq]; rfl

variable [Finite ι] (e : ι → Equiv.Perm Ω)

private def action : P.Board L ≃o P.Board L where
  toFun := P.twist L e
  invFun := P.twist L e⁻¹
  left_inv _ := by rw [← twist_mul, mul_inv_cancel, twist_one]
  right_inv _ := by rw [← twist_mul, inv_mul_cancel, twist_one]
  map_rel_iff' := by
    have m d : Monotone (P.twist L d) := (P.splitGate _ d).hom.asRel.push_mono
    intro a b
    change P.twist L e a ≤ P.twist L e b ↔ _
    refine ⟨fun h => ?_, fun h => m e h⟩
    simpa only [← twist_mul, mul_inv_cancel, twist_one] using m (e⁻¹) h

def Latch (x y : Sb (P.J X)) (δ : ℝ) : Prop :=
  ∃ a, P.steady L a ∧ dist (P.stamp L a) x ≤ δ ∧ gap (P.stamp L (P.twist L e a)) y ≤ δ

theorem twist_sup (a b) :
    P.twist L e (a ⊔ b) = P.twist L e a ⊔ P.twist L e b :=
  map_sup (P.action L e) ..

theorem latch_top : P.Latch L e ⊤ ⊤ (L.defect (len C)) := by
  have htw : P.twist L e ⊤ = ⊤ := map_top (P.action L e)
  have hs := ((P.J.relMap L.pack).dist_push_top).trans (P.scales_J.defect_eq _).le
  exact ⟨⊤,Split.stable_top _,hs,by rw [htw]; exact (gap_le_rdist ..).trans hs⟩

theorem twist_inf (a b) :
    P.twist L e (a ⊓ b) = P.twist L e a ⊓ P.twist L e b :=
  map_inf (P.action L e) ..

theorem latch_bot : P.Latch L e ⊥ ⊥ (L.defect (len C)) := by
  have htw : P.twist L e ⊥ = ⊥ := map_bot (P.action L e)
  have hs := ((P.J.relMap L.pack).dist_push_bot).trans (P.scales_J.defect_eq _).le
  exact ⟨⊥,Split.stable_bot _,hs,by rw [htw]; exact (gap_le_rdist ..).trans hs⟩

namespace Latch
variable {P L e} {x x' y y' : Sb (P.J X)} {δ ε : ℝ}

theorem mono (h : P.Latch L e x y δ) (hle : δ ≤ ε) : P.Latch L e x y ε := by
  obtain ⟨a,ha,hx,hy⟩ := h
  exact ⟨a,ha,hx.trans hle,hy.trans hle⟩

theorem nonneg (h : P.Latch L e x y δ) : 0 ≤ δ := by
  obtain ⟨_,_,hx,-⟩ := h
  exact dist_nonneg.trans hx

theorem sup (h : P.Latch L e x y δ) (k : P.Latch L e x' y' ε) :
    P.Latch L e (x ⊔ x') (y ⊔ y') (3 * L.defect (len C) + (δ + ε)) := by
  obtain ⟨a,ha,xa,ya⟩ := h
  obtain ⟨b,hb,xb,yb⟩ := k
  refine ⟨a ⊔ b,ha.sup hb, ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans (add_le_add (P.stamp_sup_error ..) ?_)
    exact (le_add_of_nonneg_right (rdist_nonneg ..)).trans
      ((rdist_sup_add_rdist_inf ..).trans (add_le_add xa xb))
  · rw [twist_sup]
    refine (gap_triangle _ _ _).trans (add_le_add ((gap_le_rdist ..).trans (P.stamp_sup_error ..)) ?_)
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans
      ((gap_sup_add_gap_inf ..).trans (add_le_add ya yb))

theorem inf (h : P.Latch L e x y δ) (k : P.Latch L e x' y' ε) :
    P.Latch L e (x ⊓ x') (y ⊓ y') (3 * L.defect (len C) + (δ + ε)) := by
  obtain ⟨a,ha,xa,ya⟩ := h
  obtain ⟨b,hb,xb,yb⟩ := k
  refine ⟨a ⊓ b,ha.inf hb, ?_, ?_⟩
  · refine (dist_triangle _ _ _).trans (add_le_add (P.stamp_inf_error ..) ?_)
    exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans
      ((rdist_sup_add_rdist_inf ..).trans (add_le_add xa xb))
  · rw [twist_inf]
    refine (gap_triangle _ _ _).trans (add_le_add ((gap_le_rdist ..).trans (P.stamp_inf_error ..)) ?_)
    exact (le_add_of_nonneg_left (gap_nonneg ..)).trans
      ((gap_sup_add_gap_inf ..).trans (add_le_add ya yb))

theorem turn (h : P.Latch L e x y δ) :
    gap ((P.turnRel L e).push x) y ≤ (δ + L.defect (len C)) + δ := by
  obtain ⟨a,_,hx,hy⟩ := h
  refine (gap_triangle _ _ _).trans (add_le_add ((gap_le_rdist ..).trans ?_) hy)
  exact (rdist_triangle _ _ _).trans (add_le_add
    (((P.turnRel L e).dist_push_right ..).trans ((dist_comm ..).le.trans hx))
    (P.stamp_twist_error ..))

theorem refines {κ : Type} [Finite κ] {M : Layout X κ} {f} {g : κ → Equiv.Perm Ω}
    (h : P.Latch L (g ∘ f) x y δ) (hr : L.Refines (len C) M f ε) :
    P.Latch M g x y (ε + δ) := by
  obtain ⟨a,ha,hx,hy⟩ := h
  obtain ⟨b,hb⟩ := P.link_refine hr
  refine ⟨b a,hb.steady ha, (dist_triangle _ _ _).trans
    (add_le_add ((dist_comm ..).le.trans (hb.stamp a)) hx), ?_⟩
  rw [← hb.twist]
  exact (gap_triangle _ _ _).trans (add_le_add
    ((gap_le_rdist ..).trans ((dist_comm ..).le.trans (hb.stamp _))) hy)

end Latch

theorem latch_mark {κ σ : Type} [Finite κ] [Finite σ] {ε δ : ℝ}
    {M : Layout X κ} {N : Layout X σ} {f g}
    (hf : N.Refines (len C) L f ε) (hg : N.Refines (len C) M g ε)
    {z : κ → BookPoint Ω} {s t}
    (h : gap (P.twist N (e ∘ f) (P.mark N (z ∘ g) s)) (P.mark N (z ∘ g) t) ≤ δ) :
    P.Latch L e (P.stamp M (P.mark M z s)) (P.stamp M (P.mark M z t)) (δ + 3*ε) := by
  rw [show δ + 3*ε = ε + (δ + (ε + ε)) by ring]
  refine Latch.refines ?_ hf
  obtain ⟨_,hb⟩ := P.link_refine hg
  have hd := (gap_nonneg ..).trans h
  refine ⟨P.mark N (z ∘ g) s,P.mixedCut_stable _ _ _, (hb.stamp_mark z s).trans (le_add_of_nonneg_left hd), ?_⟩
  exact (gap_triangle _ _ _).trans (add_le_add (((P.J.relMap N.pack).gap_push ..).trans h)
    ((gap_le_rdist ..).trans (hb.stamp_mark z t)))

end Panel
end OAI.NumberTheory.Langlands
