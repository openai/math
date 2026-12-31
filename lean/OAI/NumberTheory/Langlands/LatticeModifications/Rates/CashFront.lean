module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FaceDiscipline
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sale

import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Front and residue survival in a sale
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open Real

variable {m : Micro} {u c : ℝ}

section
variable {X : Type*} [MetricSpace X] [CAT0 X] {x y e : X} {ξ : Tits X}

lemma SaleLive.fee (h : SaleLive m u ξ x y e c) (hv : dist ξ 0 ≤ 2 * m.peak) :
    c + saleSlack m u ≤ beta ξ x y := by
  rcases h with h|⟨t,ht,ht',rfl,h⟩
  · have a := (le_abs_self _).trans ((ξ.abs_busemann x y).trans
      (mul_le_mul_of_nonneg_left hv dist_nonneg))
    unfold beta
    linarith
  · have z := ξ.busemann_interp_le x x e ht.le ht'.le
    rw [Tits.busemann_self, ← ξ.busemann_add x (interp x e t) e] at z
    unfold beta at *
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
    linarith

def aspect (x y e : X) : ℝ := dist y e / dist x y

lemma SaleLive.aspect_eq (h : SaleLive m u ξ x y e c)
    (hnear : -c < 2 * m.peak * dist x y + saleSlack m u) :
    ∃ t, 0 < t ∧ t < 1 ∧ y = interp x e t ∧
      0 < aspect x y e ∧ t * aspect x y e = 1 - t ∧
      dist y e = aspect x y e * dist x y ∧
      aspect x y e * (c + saleSlack m u) ≤ beta ξ y e := by
  obtain ⟨t,ht,ht',hye,h⟩ := h.resolve_left hnear.not_ge
  have hn := sub_pos.mpr ht'
  have hx : dist x y = t * dist x e := by rw [dist_comm, hye, dist_interp_left _ _ ht.le ht'.le]
  have he : dist y e = (1-t)*dist x e := by rw [hye, dist_interp_right _ _ ht.le ht'.le]
  have d : 0 < dist x e := by
    by_contra! hh
    have hzero := hh.antisymm dist_nonneg
    rw [hx, hzero] at hnear
    rw [dist_eq_zero.mp (show dist y e = 0 by rw [he,hzero,mul_zero]), beta_self,mul_zero] at h
    exact not_lt_of_ge h (mul_pos hn (by linarith))
  have k : t * aspect x y e = 1 - t := by
    rw [aspect,hx,he]
    field_simp
  refine ⟨_,ht,ht',hye,?_,k,?_,?_⟩
  · rw [aspect,hx,he]
    positivity
  · exact (div_mul_cancel₀ _ (show dist x y ≠ 0 by rw [hx]; positivity)).symm
  · apply le_of_mul_le_mul_left _ ht
    rwa [← mul_assoc,k]

end
open scoped Ac
open EN LForm.Cell

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  {K : LabelKit} {R : KitRep K (FB C)} {G : Geo K} {V : Vocal R G} {A : Lab K}

variable [TangentAPI.{0, 0}] [ResidueKit.{0}] [Subsingleton (Eval C)] [BT.AptAPI.{0}]

variable (q : Studio V)
  {B D : FB C} {x y e : State G A}
  {a : Portrait (V.draw x) B} {b : Portrait (V.draw y) D}
  (w : Stand a b c)

namespace Stand

open Combinatorics.Langlands

include q

omit [VelocityKit] in
lemma discounted (hu : 0 < u) (hc : 2 * m.peak * dist x y + saleSlack m u ≤ -c) :
    rk ((res C).map w.right).ker ≤ exp (-(2*m.peak^2)) := by
  have cost : 0 < -c := by exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos
    (by positivity) (saleSlack_pos m u hu)) hc
  let k := 4 * m.peak^2 / (-c)
  have hk : 0 ≤ k := by unfold k; positivity
  have kd : k * dist x y ≤ 2 * m.peak := by
    rw [show k = _ from rfl, div_mul_eq_mul_div, div_le_iff₀ cost]
    have : 2 * m.peak * dist x y ≤ -c := by linarith [saleSlack_pos m u hu]
    linear_combination (2 * m.peak) * this
  refine (rk_mono w.right_ker).trans ((panel_bound q b x hk _).trans ?_)
  rw [dist_comm, show k * -c = 4 * m.peak^2 from div_mul_cancel₀ _ cost.ne']
  apply exp_le_exp.mpr
  nlinarith [pow_le_pow_left₀ (by positivity) kd 2]

/-- Aggregate residue survival through the denominator. -/
theorem front (hu : 0 < u)
    {ι : Type} (I : Finset ι) (s : ι → Sb (R.fiber.wire A)) (scrip : ι → Stake G A)
    (cuts : ∀ i ∈ I, s i ≤ (scrip i).cut V)
    (live : ∀ i ∈ I, SaleLive m u (scrip i).dir x y e c)
    {k δ : ℝ} (hk : 0 < k)
    (price : ∀ i ∈ I, s i = ⊥ ∨ toll (scrip i).tax (saleSlack m u / 2) (dist x y) k ≤ δ)
    (tail : exp (-(2*m.peak^2)) ≤ δ) :
    let F := I.sup (fun i => b.face (s i))
    rk F ≤ rk (((res C).map w.right).push F) + I.card * δ := by
  intro F
  let f := (res C).map w.right
  let K := f.ker
  suffices h : rk (F ⊓ K) ≤ I.card * δ by
    rw [Sb.rk_eq, ← (len _).sb_push_add f F]
    exact add_le_add le_rfl h
  have hd := (exp_pos _).le.trans tail
  obtain rfl | ⟨i,hi⟩ := I.eq_empty_or_nonempty
  · simp [F]
  by_cases near : -c < 2 * m.peak * dist x y + saleSlack m u
  swap
  · refine (rk_mono inf_le_right).trans (((w.discounted q hu (le_of_not_gt near)).trans
      tail).trans ?_)
    exact le_mul_of_one_le_left hd
      (by exact_mod_cast Finset.card_pos.mpr (show I.Nonempty from ⟨_,hi⟩))
  obtain ⟨t,ht,ht',hx,hp,tk,de,-⟩ := (live i hi).aspect_eq near
  let p := aspect x y e
  let r := saleSlack m u / 2
  let T := (panel b e).ge (p * (c + r))
  have disjoint : Disjoint (F ⊓ K) T := by
    refine (panel_disjoint q b ht.le ht'.le hx ?_).mono_left (inf_le_right.trans w.right_ker)
    rw [← mul_assoc, show t*p = _ from tk]
    have := saleSlack_pos m u hu
    have hr : 0 < r := by unfold r; positivity
    linear_combination mul_pos (sub_pos.mpr ht') hr
  rw [show rk (F ⊓ K) = gap (F ⊓ K) T from by rw [gap,disjoint.eq_bot,Sb.rk_bot,sub_zero]]
  refine (gap_mono_left inf_le_left _).trans ((gap_sup_left ..).trans ?_)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  intro j hj
  rcases price j hj with nul|bound
  · rw [gap, b.rk_face, nul, Sb.rk_bot]
    have : 0 ≤ rk (b.face ⊥ ⊓ T) := by rw [Sb.rk_eq]; exact (len _).sb_nonneg _
    linarith
  have hb := (live j hj).aspect_eq near
  obtain ⟨_,_,_,_,_,_,_,charge⟩ := hb
  refine ((scrip j).shield q b (cuts j hj) e _ (p*r) ?_ (div_pos hk hp).le).trans ?_
  · intro v hb
    rw [← mul_add, show c + r + r = c + saleSlack m u by unfold r; ring]
    exact charge.trans hb.le
  · rw [de, toll, ← mul_assoc, div_mul_cancel₀ _ hp.ne', ← mul_assoc, div_mul_cancel₀ _ hp.ne']
    exact bound

end Stand
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
