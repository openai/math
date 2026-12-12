module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitPhases

/-! # Activating a digit residue

The joint-digit estimate of F5, in chart coordinates and without an upper cap.
Quantitative and exact; no macroscopic limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped NNReal Topology

variable [Digit]

variable {A : Arena} {X I J : Type}

section
variable [Arena.Laws] [Alphabet J] [AddCommGroup J]

lemma entropy_via_digit {P K R : Type} (b : K ≃ J × R) (a : A (P × K)) (u : ℝ) :
    entropy a (fun x => (b x.2).1) ≤ -(u * width J) +
      defect (fun x => (b x.2).1) a (A.anchor J u) := by
  let d : P × K ≃ J × (R × P) := (Equiv.prodComm ..).trans
    ((Equiv.prodCongr b (.refl P)).trans (Equiv.prodAssoc ..))
  rw [← A.length_anchor, ← entropy_id, ← entropy_pack_right a _ (@id J)]
  apply (entropy_key a (A.anchor J u) d (fun x => (d x).1) Equiv.addLeft).trans
  simp [d]

lemma aggregate {Y : Type} [Fintype I] [Alphabet Y] [AddCommGroup Y]
    (s : J ≃+ (I → Y)) (j : X → J) (a : A X) (u : ℝ) :
    defect j a (A.anchor J u) ≤
      ∑ i, defect (fun x => s (j x) i) a (A.anchor Y u) := by
  classical
  let t (i : I) : Y →+ J := s.symm.toAddMonoidHom.comp (AddMonoidHom.single (fun _ => Y) i)
  have aux (z : Finset I) :
      defect (fun x => ∑ i ∈ z, t i (s (j x) i)) a (A.anchor J u) ≤
        ∑ i ∈ z, defect (fun x => s (j x) i) a (A.anchor Y u) := by
    induction z using Finset.induction_on with
    | empty => simp [defect_zero]
    | @insert i z hi ih =>
      simp only [Finset.sum_insert hi]
      apply (defect_add _ _ _ _ (A.anchor J u)).trans
      rw [D_anchor, sub_self, max_self, mul_zero, add_zero]
      refine add_le_add ?_ ih
      apply (defect_comp (fun x => s (j x) i) (t i) a (A.anchor Y u) _).trans
      rw [defect_eq_zero_of_caps _ (lower_anchor A u) (upper_anchor A u), add_zero]
  have e : (fun x => ∑ i, t i (s (j x) i)) = j := by
    funext x
    apply s.injective
    simp [t]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [e] using aux Finset.univ

end

namespace Meter.Laws

variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ} (h : Laws m k toll)
include h

lemma sub_tone {Y : Type} [Alphabet Y]
    (u : ℝ) (a : A X) (z z' : X → ℂ) (w : Y → ℂ) :
    m.fee u a (tone z' w) ≤ m.fee u a (tone z w) + m.fee u a (tone (z - z') w) := by
  rw [← h.neg _ _ (tone (z - z') w)]
  apply le_trans _ (h.add_le ..)
  exact le_of_eq (congrArg _ (by ext; simp [tone, sub_mul]))

variable [Arena.Laws] {N : ℕ} [NeZero N] [Alphabet (ZMod N)]

lemma heatBlock [Alphabet X] {P : Type}
    (hk : 0 < k) {l : ℝ} {a : A X} (ha : Lower l a)
    (j : X → ZMod N) (q : X → P)
    (z : X → ℂ) {D : ℝ} (hd : 0 ≤ D) (hz : ∀ x, ‖z x‖ ≤ D)
    (predict : Refines q (z - digit ∘ j))
    {s v : ℝ≥0} (sv : s ≤ v) :
    defect j ((A.readRay q).flow v a) (A.anchor (ZMod N) (l+s)) ≤
      √(Real.log N) * (2 * (m.fee (l+s) a (tone z (whistle k N))
        + 4 * ((D + 1) * (16 * (N / k))))) := by
  apply (h.test_defect hk (le_add_of_nonneg_right s.2) (lower_flow ha q v) j).trans
  gcongr
  obtain ⟨r,rfl⟩ := (exists_add_of_le sv)
  rw [(A.readRay q).flow_add]
  apply (h.fee_flow ..).trans
  apply (h.sub_tone _ _ z _ _).trans
  refine add_le_add (h.fee_flow ..) (h.shift ha (by positivity)
    (even_wave ..) ?_ predict s).1
  intro x i
  rw [tone, norm_mul]
  exact mul_le_mul ((norm_sub_le ..).trans (add_le_add (hz _) (norm_digit _)))
    (norm_whistle hk i) (norm_nonneg _) (by positivity)

theorem digit_heated [Fintype I] [Alphabet J] [AddCommGroup J]
    {P K R : Type}
    (e : X ≃ P × K) (b : K ≃ J × R)
    (p : J ≃+ (I → ZMod N))
    (hk : 0 < k) {l u : ℝ} (hl : l ≤ u)
    {a : A X} (ha : Lower l a)
    (v : ℝ≥0) (sv : u - l ≤ v)
    (z : I → X → ℂ) {D : ℝ} (hd : 0 ≤ D) (hz : ∀ i x, ‖z i x‖ ≤ D)
    (predict : ∀ i, Refines (fun x => (e x).1)
      (fun x => z i x - digit (p (b (e x).2).1 i))) :
    entropy (raise v (run e a)) (fun x => (b x.2).1) ≤ -(u * width J) +
      ∑ i, √(Real.log N) * (2 * (m.fee u a (tone (z i) (whistle k N))
        + 4 * ((D + 1) * (16 * (N / k))))) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ≥0, u = l + s :=
    ⟨⟨u-l, sub_nonneg.mpr hl⟩, (add_sub_cancel ..).symm⟩
  have := A.alphabet (run e a)
  apply (entropy_via_digit ..).trans
  refine add_le_add le_rfl ((aggregate p ..).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  apply (h.heatBlock hk (ha.run e) _ Prod.fst (z i ∘ e.symm) hd
    (fun _ => hz ..) ?_ (show s ≤ v by exact_mod_cast (show (s:ℝ) ≤ v by linarith))).trans
  · rw [h.fee_run]
    unfold tone
    simp
  · intro x y e'
    simpa using predict i (x := e.symm x) (x' := e.symm y) (by simpa)

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
