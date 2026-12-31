module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Stencil
public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Witness
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Boundary

/-! Lower bound: finite witnessing and second, larger wheel.
Recover the tested price in expectation: gap lower bounds in
expectation follow from coarse fidelity by telescoping. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open Finset
open scoped Classical BigOperators


variable {X K : Type} [Field K]

theorem ln_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
theorem ln_le : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

@[expose]
def bandwidth (r : Finset X) (hr : r.Nonempty) : Test X K :=
  Test.mk (.diag r hr) (fun _ : Bool => 1)

theorem value_bandwidth {p : Price X K} (hp : p.Law .trivial) (r hr) :
    value p (bandwidth r hr) = p.width .trivial r * Real.log 2 := by
  have h := hp.diag_bit r hr
  rw [eval_eq hp (by exact one_ne_zero), WithBot.coe_eq_coe] at h
  simpa [bandwidth] using h

private def spanTest (a : X × X) : Test X K :=
  bandwidth {a.1, a.2} (insert_nonempty ..)

private theorem span_eq {p : Price X K} (hp : p.Law .trivial) (a) :
    value p (spanTest a) = p.gap .trivial a.1 a.2 * Real.log 2 :=
  value_bandwidth hp _ _

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : Price X K} {R : Comparisons K} {J L : ℕ}

theorem norm_micro_le (hj : 0 < J) (x : X) : ‖micro J x‖ ≤ ‖x‖ := by
  simpa using micro_norm hj (show 1 ≤ 1*J by omega) x

private theorem telescope {Y : Type} [MetricSpace Y] {D : Finset X}
    (W : Wheel D L J) (hl : 0 < L) (hj : 0 < J) {a b : X} (hd : b-a ∈ D)
    (g : X → Y) {B δ : ℝ} (hb : B/L ≤ δ)
    (faith : ∀ x y, ‖x‖ ≤ radius D L + ‖a‖ → ‖y‖ ≤ radius D L + ‖a‖ →
      dist x y ≤ dist (g x) (g y) + B) :
    dist a b ≤ (𝔼 i, J * dist (g (W.z i + micro J a)) (g (W.z i + micro J b))) + δ := by
  have rad (x : X) (hx : ‖x‖ ≤ radius D L) :
      ‖x + micro J a‖ ≤ radius D L + ‖a‖ :=
    (norm_add_le ..).trans (add_le_add hx (norm_micro_le hj a))
  have low := W.distance hj (fun x => g (x + micro J a)) hd (c := L*dist a b-B)
    (fun x hx hy => by
      have h := faith _ _ (rad _ hx) (rad _ hy)
      rw [dist_add_right, dist_self_add_right, norm_smul, Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm, dist_comm b a] at h
      exact sub_le_iff_le_add.mpr h)
  simp_rw [show ∀ x, x + micro J (b-a) + micro J a = x + micro J b from fun x => by
    rw [micro, micro, micro, smul_sub, add_assoc, sub_add_cancel]] at low
  rw [← mul_expect]
  have hl' : 0 < (L:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hl'
  linarith only [low,(div_le_iff₀ hl').mp hb]

variable [PlacementAPI]

/-- Recover the price (to within one) on finite average at
microscopic placements in any coarse copy. -/
theorem lower (mini : H.ModularMinimal R) (hom : H.Homogeneous)
    (T : Test X K) {U : ℝ} (hu : 0 ≤ U) :
    ∃ tests S, 0 ≤ S ∧ ∀ J : ℕ, 0 < J → ∃ c : Sample X,
      (∀ i, ‖c.z i‖ ≤ S) ∧
      ∀ {Y : Type} [MetricSpace Y] [CAT0 Y] [Nonempty Y] [CompleteSpace Y]
        {p : Price Y K}, p.MetricLaw .trivial → p.Respects R →
        ∀ {f}, Coarse H p f S U tests →
        value H T - 1 ≤ 𝔼 i,
          J * value (p.along (fun w => f (c.z i + micro J w))) T := by
  obtain ⟨tests,pairs,δ,hd,verify⟩ := witness mini T zero_lt_one
  let more := tests ∪ pairs.image spanTest
  obtain ⟨A,ha,supply⟩ := stencil mini.toMetricLaw hom more hu (mul_pos hd ln_pos)
  obtain ⟨M,hm,norm⟩ := cap pairs (fun a => ‖a.1‖)
  let D := pairs.image (fun a => a.2-a.1)
  obtain ⟨L,hl,loss⟩ := divide (2*A+3+2*U) hd
  let S := radius D L + M + A
  have rad := radius_nonneg D L
  refine ⟨more,S, by unfold S; positivity, ?_⟩
  intro J hj
  have jpos : 0 < (J:ℝ) := by positivity
  obtain ⟨s,norms,use_s⟩ := supply J hj
  obtain ⟨W⟩ := exists_wheel D hl hj
  have centers (i) := (W.norm i).trans (le_add_of_nonneg_right hm)
  refine ⟨⟨W.Ω × s.Ω, fun i => W.z i.1 + s.z i.2⟩, fun i =>
    (norm_add_le ..).trans (add_le_add (centers i.1) (norms i.2)), ?_⟩
  intro Y _ _ _ _ p law respects f coarse
  let g := s.smooth f
  let shift i w := g (W.z i + micro J w)
  let P i := (p.along (shift i)).scale J
  have sub i := law.toLaw.along (shift i)
  have rules (i) : (P i).Law .trivial := (sub i).scale_trivial jpos
  have val i t : value (P i) t = J * value (p.along (shift i)) t :=
    value_scale (sub i) jpos _
  suffices value H T ≤ (𝔼 i, value (P i) T) + 1 by
    apply (sub_le_iff_le_add.mpr this).trans
    change _ ≤ 𝔼 i : W.Ω × s.Ω,
      J * value (p.along (fun w => f (W.z i.1 + s.z i.2 + micro J w))) T
    rw [avg_prod]
    apply expect_le_expect
    intro i _
    dsimp only
    rw [val, ← mul_expect]
    apply mul_le_mul_of_nonneg_left _ jpos.le
    simp_rw [add_right_comm (W.z i) (s.z _) (micro J _)]
    exact jensen law (fun j w => f (W.z i + micro J w + s.z j)) T
  have upper i t (ht : t ∈ more) :
      value (P i) t ≤ value H t + δ*Real.log 2 := by
    rw [val]
    exact (use_s law coarse _ (add_le_add (centers i) le_rfl)).2 t ht
  apply verify P rules (fun i => respects_scale (respects.along _) jpos.le)
  · intro i t ht
    exact (upper i t (mem_union_left _ ht)).trans (add_le_add le_rfl
      (mul_le_of_le_one_right hd.le ln_le))
  · intro i a ha
    have h := upper i _ (mem_union_right _ (mem_image_of_mem spanTest ha))
    rw [span_eq (rules i), span_eq mini.toLaw, mini.gap_eq, ← add_mul] at h
    exact le_of_mul_le_mul_right h ln_pos
  · intro a pa
    have eq i : (P i).gap .trivial a.1 a.2 =
        J * dist (shift i a.1) (shift i a.2) := by
      apply mul_right_cancel₀ ln_pos.ne'
      rw [← span_eq (rules i), val, span_eq (sub i), Price.along_gap, law.gap_eq, mul_assoc]
    simp_rw [eq]
    refine telescope W hl hj (mem_image.mpr ⟨a,pa,rfl⟩) g loss ?_
    have close (x) (hx : ‖x‖ ≤ radius D L + ‖a.1‖) :
        ‖x‖ ≤ S ∧ dist (g x) (f x) ≤ A := by
      have h : ‖x‖ + A ≤ S :=
        add_le_add (hx.trans (add_le_add le_rfl (norm a pa))) le_rfl
      exact ⟨(le_add_of_nonneg_right ha).trans h, (use_s law coarse x h).1⟩
    intro x y hx hy
    obtain ⟨hx,cx⟩ := close x hx
    obtain ⟨hy,cy⟩ := close y hy
    linarith only [cx,cy,(abs_le.mp (coarse.gap x y hx hy)).1,dist_comm (g x) (f x),
      dist_triangle4 (f x) (g x) (g y) (f y)]

end OAI.NumberTheory.Langlands.Tensor.HeightProof
